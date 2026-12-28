import Lean

/-!
Checks that `Challenge.lean` states the theorems that `leanSphincs` proves, without the sandbox and the kernel
replay of `lake comparator`. Run from `formal/` after `lake build` and `lake build Challenge`:

    lake env lean --run scripts/CheckChallenge.lean

For each theorem of `comparator.json`, the two modules are imported in separate environments. The theorem of
`leanSphincs` must be a theorem with the same universe parameters and type as the one of `Challenge`, and every
constant the statement depends on (through types, the values of definitions, and constructors) must be the
same declaration in both. Types are compared as terms, with their instance arguments. Exits 1 and lists what
differs.
-/

open Lean

/-- The constants that the statements `roots` depend on in `env`: for a theorem only its type, for a definition
also its value, for an inductive type also its constructors. -/
def dependencies (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  repeat
    match todo with
    | [] => break
    | name :: rest =>
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | continue
      let mut used := info.type.getUsedConstants
      match info with
      | .defnInfo v => used := used ++ v.value.getUsedConstants
      | .opaqueInfo v => used := used ++ v.value.getUsedConstants
      | .inductInfo v => used := used ++ v.ctors.toArray
      | .ctorInfo v => used := used.push v.induct
      | .recInfo v => used := used ++ v.all.toArray
      | _ => pure ()
      todo := used.toList ++ todo
  return seen

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let config ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let challengeModule := (← IO.ofExcept <| config.getObjValAs? String "challenge_module").toName
  let solutionModule := (← IO.ofExcept <| config.getObjValAs? String "solution_module").toName
  let theorems := (← IO.ofExcept <| config.getObjValAs? (Array String) "theorem_names").map String.toName
  let challenge ← importModules #[{ module := challengeModule }] {}
  let solution ← importModules #[{ module := solutionModule }] {}
  let mut errors := #[]
  for name in theorems do
    unless (challenge.find? name).any (·.isTheorem) do
      errors := errors.push s!"{challengeModule} has no theorem {name}"
  let deps := dependencies challenge theorems
  for name in deps do
    let some c := challenge.find? name | continue
    let some s := solution.find? name |
      errors := errors.push s!"{solutionModule} has no {name}"
      continue
    let same :=
      if c.isTheorem then s.isTheorem && c.levelParams == s.levelParams && c.type == s.type
      else c == s
    unless same do
      errors := errors.push s!"{name} differs between {challengeModule} and {solutionModule}"
  for e in errors do
    IO.eprintln s!"error: {e}"
  if errors.isEmpty then
    IO.println s!"ok: {theorems.size} statements of {challengeModule} ({deps.size} constants) match {solutionModule}"
    return 0
  return 1
