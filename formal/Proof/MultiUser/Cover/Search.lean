module

public import Proof.MultiUser.Cover.Certificate

@[expose] public section

/-!
# Looking for a certificate

A `Certificate` names a tuning of `momentBound` and a value that the kernel then checks. This
file finds them: `Search.tune` looks for a tuning with a small bound, and `Search.certificate`
prints the certificate as a theorem to paste.

    #eval Search.certificate "standard_users40" "table_17_10" table_17_10
      (h := 30) (b := 20) (ν := 40) (r := 130687)

The last level `L` is the last row of the table unless given. No proof uses this file. A poor
tuning gives a weaker bound and never a wrong one.
-/

namespace leanSphincs.MultiUser.Cover.Search

/-- `log₂ q` for `0 < q`, to print. -/
def log2 (q : ℚ) : Float :=
  let n := q.num.natAbs
  let d := q.den
  if n == 0 then -1.0e9 else
  let en := n.log2
  let ed := d.log2
  let m := (n <<< (64 + ed)) / (d <<< en)
  Float.log2 (Float.ofNat m) - 64.0 + (Float.ofNat en - Float.ofNat ed)

/-- Threshold number `x`: `(4 + x mod 4) / 4 · 2^(x / 4 - 256)`, increasing in `x`. -/
def threshold (x : ℕ) : ℚ := ((4 + x % 4 : ℕ) : ℚ) / 4 * 2 ^ (x / 4) / 2 ^ 256

/-- A tuning with a small `momentBound`, and the bound: a coarse scan of the threshold at the
slope `44 ν`, then steps along the threshold and the slope for as long as one of them lowers the
bound. -/
def tune (table : List (List (ℕ × ℕ))) (h b ν r L pb pt : ℕ) : Tuning × ℚ := Id.run do
  let f := fun (x σ : ℕ) => momentBound (tableMoment table) h b ν r (threshold x) σ pb pt L
  let σ₀ := max 1 (44 * ν)
  let mut x := 0
  let mut σ := σ₀
  let mut best := f 0 σ₀
  for i in [1:33] do
    let v := f (32 * i) σ₀
    if v < best then
      x := 32 * i
      best := v
  for step in [16, 4, 1] do
    let slopeStep := max 1 (σ₀ * step / 64)
    for _ in [0:16] do
      let mut moved := false
      let v := f (x + step) σ
      if v < best then
        x := x + step
        best := v
        moved := true
      if step ≤ x then
        let v := f (x - step) σ
        if v < best then
          x := x - step
          best := v
          moved := true
      let v := f x (σ + slopeStep)
      if v < best then
        σ := σ + slopeStep
        best := v
        moved := true
      if slopeStep < σ then
        let v := f x (σ - slopeStep)
        if v < best then
          σ := σ - slopeStep
          best := v
          moved := true
      if !moved then break
  return ({ θ := threshold x, σ := σ, L := L, pb := pb, pt := pt }, best)

/-- `(m, k)` with `q ≤ m / 1000 / 2^k` and `500 < m ≤ 1000`, for `0 < q ≤ 1`. -/
def roundUp3 (q : ℚ) : ℕ × ℕ :=
  let k := (1 / q).floor.toNat.log2
  ((q * 2 ^ k * 1000).ceil.toNat, k)

/-- A threshold `m / 2^e` as Lean source. -/
def showThreshold (θ : ℚ) : String := s!"{θ.num} / 2 ^ {θ.den.log2}"

/-- Print a certificate for the largest covered fraction among `2^ν` users on a key of height
`h` that keeps `2^b` instances and signs `r` times, as a theorem called `name` about the table
called `tableName`. The last level `L` is the last row of the table unless given; it must
satisfy `r < (L + 2) · 2^b`. -/
def certificate (name tableName : String) (table : List (List (ℕ × ℕ))) (h b ν r : ℕ)
    (L : ℕ := table.length - 1) (pb : ℕ := 4) (pt : ℕ := 8) : IO Unit := do
  if (L + 2) * 2 ^ b ≤ r then
    IO.println s!"-- {name}: too many signatures, the table needs a row {r / 2 ^ b - 1}"
    return
  let (t, v) := tune table h b ν r L pb pt
  let (m, k) := roundUp3 v
  let orders := if pb == 4 && pt == 8 then "" else s!", pb := {pb}, pt := {pt}"
  IO.println s!"theorem {name} :"
  IO.println s!"    Certificate {tableName} (h := {h}) (b := {b}) (ν := {ν}) (r := {r})"
  IO.println (s!"      \{ θ := {showThreshold t.θ}, σ := {t.σ}, L := {t.L}{orders} }" ++
    s!" ({m} / 1000 / 2 ^ {k}) := by decide +kernel")
  IO.println s!"-- log₂ of the bound: {log2 v}"

end leanSphincs.MultiUser.Cover.Search

end
