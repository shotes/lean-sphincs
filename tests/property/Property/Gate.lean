import Support
import Hedgehog

/-!
# The record of the Lean build

`python3 scripts/check.py` says that `formal/` is the tree built last: it compares `formal/BUILT`, which
`scripts/check.py --built` writes after a build, with a hash of the Lean sources.

A reader who trusts that line does not run the build, which takes long.

Here the record is taken on a copy of the repository with one change (`oracle/gate.py`), and it must change with it.

```
lake exe gate-property            # 100 cases of each.
```
-/

open Hedgehog Support

namespace GateProperty

/-- A file of `formal/`, and its size. -/
structure Tracked where
  path : String
  size : Nat

/-- What `lake build` reads besides the Lean sources: the targets and their options, the toolchain, and the
revisions of the dependencies. -/
def configuration : List String :=
  ["formal/lakefile.toml", "formal/lean-toolchain", "formal/lake-manifest.json"]

/-- One bit of one of the files flipped. -/
def flipped (oracle : Oracle) (files : List Tracked) : Property IO := propertyM do
  let file ← forAllWith (·.path) (Gen.element files)
  let position ← forAll (Gen.nat (.constant 0 (file.size - 1)))
  let bit ← forAll (Gen.nat (.constant 0 7))
  pure do
    (← oracle.ask ["flip", file.path, toString position, toString bit]) === "changed"

/-- The last line of a source moved to the start of the next one. -/
def moved (oracle : Oracle) (sources : Nat) : Property IO := propertyM do
  let i ← forAll (Gen.nat (.constant 0 (sources - 2)))
  pure do
    (← oracle.ask ["move", toString i]) === "changed"

/-- A source renamed, so that no target builds it. -/
def renamed (oracle : Oracle) (files : List Tracked) : Property IO := propertyM do
  let file ← forAllWith (·.path) (Gen.element files)
  pure do
    (← oracle.ask ["rename", file.path, file.path ++ ".lean"]) === "changed"

/-- An empty source added next to a source. -/
def emptyAdded (oracle : Oracle) (files : List Tracked) : Property IO := propertyM do
  let file ← forAllWith (·.path) (Gen.element files)
  pure do
    let stem := String.ofList (file.path.toList.take (file.path.length - ".lean".length))
    (← oracle.ask ["add", stem ++ "Added.lean"]) === "changed"

end GateProperty

open GateProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "gate"
  let files := ((← oracle.askIO ["files"]).splitOn "\t").filterMap fun word =>
    match word.splitOn ":" with
    | [path, size] => size.toNat?.bind fun size => if size > 0 then some (Tracked.mk path size) else none
    | _ => none
  let sources := files.filter (·.path.endsWith ".lean")
  let config := files.filter (configuration.contains ·.path)
  let some count := (← oracle.askIO ["sources"]).toNat? | throw (IO.userError "the oracle gave no count")
  if sources.length ≠ count ∨ config.length ≠ configuration.length then
    throw (IO.userError s!"formal/ has {sources.length} sources and {config.length} configuration files")
  let ok ← checkGroup "gate" [
    ("a bit of a Lean source changes the record", (flipped oracle sources).withTests cases)] select
  -- Each of these fails, and the group passes while it does: findings/gate.md.
  let found ← checkGroup "gate, findings" [
    ("a bit of the build's configuration changes the record", (flipped oracle config).withTests cases),
    ("a line moved from a source to the next changes the record", (moved oracle count).withTests cases),
    ("a source renamed changes the record", (renamed oracle sources).withTests cases),
    ("an empty source added changes the record", (emptyAdded oracle sources).withTests cases)]
    select (mustFail := true)
  pure (if ok && found then 0 else 1)
