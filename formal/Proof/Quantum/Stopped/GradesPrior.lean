module

public import Proof.Quantum.Stopped.Diagonal
public import Proof.Quantum.Stopped.GradesRuntime
public import Proof.Quantum.Stopped.GradesBudget

@[expose] public section

/-!
# The prior window mass from the record grade

A state supported on record grade at most `t` (`GradesRuntime`), whose excluded cells are `Null`
for the message of each basis state (structural cells, cells visited for other messages), puts
average mass at most `priorRate (k t) L = k t L / 2^160` times its trace on the basis states whose
records meet the fresh window, `k` bounding the labels per cell. Only eligible labels can meet a
window (`exists_mem_window_iff`), and these are at most `k t` on the diagonal support
(`card_eligible_le_of_dbGrade`); `Diagonal`'s adaptive count does the rest. The message, hence the
address map, may depend on the basis state; the state is never assumed independent of it.
-/

open Finset
open _root_.Quantum _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Stopped

namespace Grades

variable {X Y Λ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq Λ]

/-- Only eligible labels meet a window. -/
theorem exists_mem_window_iff (addr : Base → Λ) (lab : X → Finset Λ) (R : Finset X) (b : Base)
    (L : ℕ) : (∃ d ∈ R.biUnion lab, d ∈ window addr b L) ↔
      ∃ d ∈ eligible addr lab R, d ∈ window addr b L := by
  constructor
  · rintro ⟨d, hd, hw⟩
    obtain ⟨i, -, hi⟩ := Diagonal.mem_window.1 hw
    exact ⟨d, mem_eligible.2 ⟨mem_biUnion.1 hd, _, hi⟩, hw⟩
  · rintro ⟨d, hd, hw⟩
    exact ⟨d, mem_biUnion.2 (mem_eligible.1 hd).1, hw⟩

/-- **The prior window mass.** -/
theorem avg_diagMass_prior_le {α : Type} [Fintype α] (db : α → Database X Y) {E : Finset X}
    {t : ℕ} {σ : Matrix α α ℂ} (hpsd : σ.PosSemidef)
    (hσ : QuerySupportedOn (fun a ↦ dbGrade E (db a)) (Set.Iic t) σ) (addr : α → Base → Λ)
    (haddr : ∀ a, Function.Injective (addr a)) (lab : X → Finset Λ)
    (hnull : ∀ a, Null (addr a) lab E) {k : ℕ} (hk : ∀ x, (lab x).card ≤ k) (L : ℕ) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ (supp (db a)).biUnion lab, d ∈ window (addr a) b L} σ) ≤
      priorRate (k * t) L * ENNReal.ofReal σ.trace.re := by
  have hset : ∀ b, {a | ∃ d ∈ (supp (db a)).biUnion lab, d ∈ window (addr a) b L} =
      {a | ∃ d ∈ eligible (addr a) lab (supp (db a)), d ∈ window (addr a) b L} := fun b ↦
    Set.ext fun a ↦ exists_mem_window_iff (addr a) lab (supp (db a)) b L
  simp only [hset]
  exact avg_diagMass_window_le_adaptive addr haddr _ L hpsd
    (card_eligible_le_of_dbGrade db hσ addr lab hnull hk)

end Grades

end leanSphincs.QuantumGame.Stopped
