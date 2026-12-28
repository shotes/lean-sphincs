import Lean

/-!
Sends every declaration of the `leanSphincs` library (the modules under `Model/`, `Scheme/`, `Statements/` and
`Proof/`) to the kernel again, from the built `.olean` files. Run from `formal/` after `lake build`:

    lake env lean --run scripts/CheckKernel.lean [jobs]

`lake build` checks a declaration with the kernel when it adds it, unless the option that turns the kernel's
type checking off is set for that declaration. A command can set it for one declaration of its own without
writing the option's name, which neither the guards of `leanSphincs.lean` and `StatementsCheck.lean` nor
`scripts/check.py` see. This check does not depend on how the declarations were added:

* every theorem, definition and opaque constant is checked under a fresh name against the library, in `jobs`
  threads (8 by default);
* the inductive types, with their constructors and recursors, and what they depend on, are replayed into the
  environment of the library's imports from other packages (`Lean.Kernel.Environment.replay`);
* no declaration depends on itself, through the others.

Declarations from other packages (Mathlib, VCVio, …) are not checked again; `lake comparator` replays them as
well. Exits 1 and lists the declarations that the kernel rejects.
-/

open Lean

def isLibraryModule (module : Name) : Bool :=
  [`leanSphincs, `Model, `Scheme, `Statements, `Proof].any (·.isPrefixOf module)

/-- The declaration that checks `info` under a fresh name, or `none` for an inductive type, a constructor, a
recursor, an axiom (`AxiomsCheck.lean` lists them) or an unsafe or partial constant (which a proof cannot use). -/
def freshDecl? (info : ConstantInfo) : Option Declaration :=
  let fresh := `_checkKernel ++ info.name
  match info with
  | .thmInfo v => some (.thmDecl { v with name := fresh, all := [fresh] })
  | .defnInfo v => if v.safety == .safe then some (.defnDecl { v with name := fresh, all := [fresh] }) else none
  | .opaqueInfo v => if v.isUnsafe then none else some (.opaqueDecl { v with name := fresh, all := [fresh] })
  | _ => none

/-- The node of `name` in the dependency graph: an inductive type, its constructors and its recursors (and the
other types of a mutual block) are one node. -/
def node (constants : Std.HashMap Name ConstantInfo) (name : Name) : Name :=
  match constants[name]? with
  | some (.inductInfo v) => v.all.headD name
  | some (.ctorInfo v) => match constants[v.induct]? with
    | some (.inductInfo w) => w.all.headD v.induct
    | _ => v.induct
  | some (.recInfo v) => v.all.headD name
  | _ => name

/-- A declaration of the library that depends on itself through the others, if there is one. -/
def findCycle (constants : Std.HashMap Name ConstantInfo) (edges : Std.HashMap Name (Array Name)) :
    Option Name := Id.run do
  -- 1: on the current path, 2: done.
  let mut state : Std.HashMap Name Nat := {}
  for (root, _) in edges.toList do
    if state.contains root then continue
    let mut stack : Array (Name × Nat) := #[(root, 0)]
    state := state.insert root 1
    while !stack.isEmpty do
      let (n, i) := stack.back!
      let out := edges.getD n #[]
      if i < out.size then
        stack := stack.set! (stack.size - 1) (n, i + 1)
        let m := node constants out[i]!
        if m == n then
          if constants[n]?.any (·.isInductive) then continue else return some n
        match state[m]? with
        | some 1 => return some m
        | some _ => pure ()
        | none =>
          state := state.insert m 1
          stack := stack.push (m, 0)
      else
        state := state.insert n 2
        stack := stack.pop
  return none

unsafe def main (args : List String) : IO UInt32 := do
  let jobs := max 1 ((args.head?.bind String.toNat?).getD 8)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `leanSphincs }] {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut outside : NameSet := {}
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isLibraryModule module then
      for name in data.constNames, info in data.constants do
        constants := constants.insert name info
      for i in data.imports do
        unless isLibraryModule i.module do outside := outside.insert i.module
  let decls := constants.toArray.filterMap fun (name, info) => (freshDecl? info).map (name, ·)
  -- Theorems, definitions and opaque constants, in parallel.
  let kernelEnv := env.toKernelEnv
  let next ← IO.mkRef 0
  let tasks ← (List.range jobs).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut rejected := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (name, decl) := decls[i]? | break
      if let .error e := kernelEnv.addDeclCore 0 0 decl (cancelTk? := none) then
        rejected := rejected.push s!"{name}: {← (e.toMessageData {}).toString}"
    return rejected
  -- Inductive types, and what they depend on, replayed into the imports from other packages.
  let mut inductives : NameSet := {}
  let mut todo := constants.toList.filterMap fun (name, info) =>
    if info.isInductive || info.isCtor || info matches .recInfo _ then some name else none
  repeat
    let name :: rest := todo | break
    todo := rest
    if inductives.contains name then continue
    let some info := constants[name]? | continue
    inductives := inductives.insert name
    todo := info.getUsedConstantsAsSet.toList ++ todo
  let replayed := inductives.toList.foldl (init := {}) fun (m : Std.HashMap Name ConstantInfo) n =>
    m.insert n constants[n]!
  let base ← importModules (outside.toArray.map ({ module := · })) {}
  let mut errors := #[]
  try
    discard <| base.toKernelEnv.replay replayed
  catch e =>
    errors := errors.push s!"inductive types: {e}"
  -- No declaration depends on itself.
  let edges := constants.fold (init := {}) fun (m : Std.HashMap Name (Array Name)) name info =>
    if info.isUnsafe || info.isPartial then m else
    let n := node constants name
    let used := info.getUsedConstantsAsSet.toArray.filter fun c =>
      constants[c]?.any fun i => !i.isUnsafe && !i.isPartial
    m.insert n (m.getD n #[] ++ used)
  if let some name := findCycle constants edges then
    errors := errors.push s!"{name} depends on itself"
  for t in tasks do
    errors := errors ++ (← IO.ofExcept t.get)
  for e in errors do
    IO.eprintln s!"error: {e}"
  if errors.isEmpty then
    IO.println s!"ok: the kernel accepts the {constants.size} declarations of leanSphincs \
      ({decls.size} checked under a fresh name, {replayed.size} replayed with the inductive types)"
    return 0
  return 1
