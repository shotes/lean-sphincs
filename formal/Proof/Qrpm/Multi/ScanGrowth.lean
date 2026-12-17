module

public import Proof.Qrpm.Multi.Incidence

@[expose] public section

/-!
# Weighted growth and charges of the global digest potential

The global potential `gPot` weighs every occupied live cell and every occupied hardwired cell off
the exclusion sets by the number of incident digest labels of **all** users whose key is not yet
requested. On `DigestLoad1024` these weights are at most `G = 1024` on `h` cells and one on rate
cells (`gWeights_le1024`), so:

* `gPot_growth`: the potential is a `Prior.Growth` charge of `runtimeR` with cost
  `Scan.wCost Hh Hk Hk' G`: `G` on every quantum call and classical read, in both directions,
  `G` on a program off the exclusion sets, nothing on an excluded program or a record. No
  assumption on the adversary, the workspace or the memory.
* `wCost_le_gDirect`, `wCost_prog_excluded`: every port charge is at most `gDirect = G` (a
  direct call), an excluded program costs nothing.
* `gPot_le_mul`, `gPot_eq_zero`, `gPot_init`: the potential is at most `G` times the full grade,
  hence zero wherever the full grade vanishes (setup installs only excluded rows) and on the
  initial register.
* `gSign`: the charge of one signing request whose programmed reads are at most
  `3 (L + numLayers 2^19)`: `3 G (L + numLayers 2^19)`; `gSlack = 38` the retirement slack (two
  structural bases and thirty-six self-aliases, not `G`).
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open leanSphincs.QuantumGame.Qrpm.FullPrior (fullGrade fullCost progCost)
open Spec Private QuantumBridge Stopped _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

/-- The direct charge of one call: at most `G = 1024` incident labels of all users per `h` cell. -/
abbrev gDirect : ℕ := 1024

/-- The retirement slack of a first keyed request: two structural bases and thirty-six aliases. -/
abbrev gSlack : ℕ := 38

/-- **The charge of one signing request**: `G` times its `3 (L + numLayers 2^19)` reads. -/
abbrev gSign (p : Profile) : ℕ :=
  letI := p.params
  3072 * (Stopped.limit p + numLayers * 2 ^ 19)

theorem gSign_eq (p : Profile) :
    gSign p = 3 * gDirect * (letI := p.params; Stopped.limit p + numLayers * 2 ^ 19) := rfl

variable {n : ℕ} {P root : Fin n → Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
  (Hh : Finset Z) (Hk Hk' : Finset X)

/-- **The global potential grows by `G` times the full port charge** along `runtimeR`, on
`DigestLoad1024`, at every keyed memo. -/
theorem gPot_growth (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (hinj : Function.Injective P) (hs : DigestLoad1024 P root k k' π) {S : Type} [DecidableEq S]
    [Fintype S] {M : Type} [Fintype M] [DecidableEq M] (m₀ : Finset S × M)
    (t : Keyed.Memo (Keyed.Key n)) :
    Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (gPot P root k k' π Hh Hk Hk' t)
      (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect) :=
  Parallel.Qrpm.Scan.growth Hh Hk Hk' (gWeights_le1024 hP hr hinj hs t) m₀

section cost

variable {S : Type} [DecidableEq S] {M : Type}

theorem wCost_le_gDirect (i : (recHwSpec X Z S M).Port) :
    Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect i ≤ gDirect := by
  unfold Parallel.Qrpm.Scan.wCost
  have h : fullCost Hh Hk Hk' (S := S) (M := M) i ≤ 1 := by
    rcases i with ((i | i) | c) | r
    · exact le_rfl
    · exact le_rfl
    · rcases c with ⟨z, v⟩ | ⟨x, v⟩ | ⟨x, v⟩ <;>
        simp only [fullCost, progCost, Qrom.Assembly.PriorGrade.cellCost] <;> split_ifs <;> omega
    · exact Nat.zero_le 1
  exact (Nat.mul_le_mul_left gDirect h).trans_eq (Nat.mul_one _)

theorem wCost_prog_excluded {c : HwProg X Z} (hc : progCost Hh Hk Hk' c = 0) :
    Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect (.inl (.inr c)) = 0 := by
  unfold Parallel.Qrpm.Scan.wCost
  simp only [fullCost, hc, Nat.mul_zero]

end cost

/-- **The potential is at most `G` times the full grade.** -/
theorem gPot_le_mul (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (hinj : Function.Injective P) (hs : DigestLoad1024 P root k k' π)
    (t : Keyed.Memo (Keyed.Key n)) {N' : Type} (s : HwReg X Z N') :
    gPot P root k k' π Hh Hk Hk' t s ≤ gDirect * fullGrade Hh Hk Hk' s :=
  Parallel.Qrpm.Scan.weightGrade_le_mul Hh Hk Hk' (gWeights_le1024 hP hr hinj hs t) s

/-- **Zero potential where the full grade vanishes**, at every memo. -/
theorem gPot_eq_zero (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (hinj : Function.Injective P) (hs : DigestLoad1024 P root k k' π)
    (t : Keyed.Memo (Keyed.Key n)) {N' : Type} {s : HwReg X Z N'}
    (h : fullGrade Hh Hk Hk' s = 0) : gPot P root k k' π Hh Hk Hk' t s = 0 := by
  have := gPot_le_mul Hh Hk Hk' hP hr hinj hs t s
  rw [h, Nat.mul_zero] at this
  exact Nat.le_zero.mp this

variable (P root k k' π) in
/-- The initial register has potential zero. -/
theorem gPot_init (t : Keyed.Memo (Keyed.Key n)) {N' : Type} (m : N') :
    gPot P root k k' π Hh Hk Hk' t
      (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m) : HwReg X Z N') = 0 :=
  Parallel.Qrpm.Scan.weightGrade_init _ Hh Hk Hk' m

end leanSphincs.QuantumGame.Multi.Qrpm

end
