module

public import Proof.Quantum.Stopped.Structure
public import Proof.Quantum.Hybrid.Disclose

@[expose] public section

/-!
# Hidden structural masses through the address

The joint mass of every query, at one call, to a cell of a ranked table (`RankedTable`) with a
secret dependency, for all ranks at once and without a hybrid per rank. The source is unique: the
position is read off the queried input by its address (`RankedTable.addr`), independently of the
hidden values, so the input names its dependencies, and the cell carries the value of each
dependency (`carry`). The adaptive view lemma of `Quantum.Xmss.Hybrid.Disclose`
(`sum_queryWeight_view_le`) then charges each query the chance that a secret dependency lands in
the carried set.

* `secretSet cellAt lab v`: the inputs whose counted cell (`cellAt`) is the cell, at the values `v`,
  of a position with a dependency that is secret for the label of the input (`SecretDep`); an
  unsealed hidden cell is one (`RankedTable.HiddenCell.secretDep`).
* `sum_queryWeight_secret_le` (**the joint structural mass**): under the lazy-sampling property,
  the masses of `secretSet` add up over the table values to at most `κ` times the traces, where `κ`
  bounds `∑ |carry z s'| / |Y|` over the dependencies `s'` of the addressed position.
* `sum_queryWeight_unique_le` (**unique predecessor**): when every counted address has at most one
  dependency, whose value its cell carries literally, the mass is `1 / |Y|` per call;
  `avg_queryWeight_unique_le` on average over the uniform table.
* `sum_range_queryWeight_secret_le`: summed over the first `n` calls, `n κ`: the charge is per
  call, independent of the table size; the verifier's deterministic reads are calls like the
  adversary's and are charged by their number.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.Stopped

open Quantum QuantumRuntime Quantum.Xmss.Hybrid

namespace RankedTable

variable {Pos D Y : Type} (T : RankedTable Pos D Y)

/-- The inputs whose counted cell is the cell, at the values `v`, of a position with a dependency
that is secret for the label of the input. -/
def secretSet {ι : Type*} {α : ι → Type*} (cellAt : ∀ i, α i → Option D)
    (lab : ∀ i, α i → Finset Pos) (v : Pos → Y) : ∀ i, Set (α i) :=
  fun i ↦ {p | ∃ s, cellAt i p = some (T.cell s v) ∧ T.SecretDep ↑(lab i p) s}

/-- The dependencies of the position addressed by a counted cell. -/
def srcsAt {ι : Type*} {α : ι → Type*} (cellAt : ∀ i, α i → Option D) (i : ι) (p : α i) :
    Finset Pos :=
  ((cellAt i p).bind T.addr).elim ∅ T.deps

theorem srcsAt_cell {ι : Type*} {α : ι → Type*} {cellAt : ∀ i, α i → Option D} {i : ι}
    {p : α i} {s : Pos} {v : Pos → Y} (h : cellAt i p = some (T.cell s v)) :
    T.srcsAt cellAt i p = T.deps s := by
  simp [srcsAt, h, T.addr_cell]

variable [Fintype Pos] [DecidableEq Pos] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **The joint structural mass.** Under the lazy-sampling property for the label `lab`, let
`cellAt i p` be the cell counted at the input `p` of port `i` (none outside the ports `P`) and let
the cell of `s` carry the value of each dependency `s'` in `carry (cell s v) s'`. Then the masses of
the inputs counting the cell of a position with a secret dependency add up over the table values to
at most `κ` times the traces, where `κ` bounds `∑ₛ' |carry z s'| / |Y|` over the dependencies of
the position `z` addresses. -/
theorem sum_queryWeight_secret_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carry : D → Pos → Finset Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, v s' ∈ carry (T.cell s v) s') (κ : ℝ≥0∞)
    (hκ : ∀ i p z s, cellAt i p = some z → T.addr z = some s →
      ∑ s' ∈ T.deps s, ((carry z s').card : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      κ * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  refine sum_queryWeight_view_le (D := fun _ : Pos ↦ Y) R I lab x ρ hρ j P hview
    (fun v ↦ T.secretSet cellAt (fun _ p ↦ lab p.2) v) (fun v i hi ↦ ?_) (T.srcsAt cellAt)
    (fun i p s' _ ↦ (cellAt i p).elim ∅ fun z ↦ carry z s') (fun _ _ _ _ _ ↦ rfl)
    (fun v i p hp ↦ ?_) κ (fun i p v ↦ ?_)
  · ext p
    simp [secretSet, hcell i p hi]
  · obtain ⟨s, hc, s', hs', hk⟩ := hp
    refine ⟨s', by rw [T.srcsAt_cell hc]; exact hs', fun hm ↦ hk (Known.revealed hm), ?_⟩
    simp only [hc, Option.elim_some]
    exact hcarry s v s' hs'
  · cases hz : cellAt i p with
    | none => simp [srcsAt, hz]
    | some z =>
      cases ha : T.addr z with
      | none => simp [srcsAt, hz, ha]
      | some s =>
        simp only [srcsAt, hz, ha, Option.bind_some, Option.elim_some]
        exact hκ i p z s hz ha

/-- **The joint structural mass over the first `n` calls**: `n κ` times the traces. -/
theorem sum_range_queryWeight_secret_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (n : ℕ)
    (P : spec.Port → Prop) (hview : ∀ j < n, ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carry : D → Pos → Finset Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, v s' ∈ carry (T.cell s v) s') (κ : ℝ≥0∞)
    (hκ : ∀ i p z s, cellAt i p = some z → T.addr z = some s →
      ∑ s' ∈ T.deps s, ((carry z s').card : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ j ∈ Finset.range n, ∑ v,
        R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      n * κ * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  calc _ ≤ ∑ _j ∈ Finset.range n, κ * ∑ v, ENNReal.ofReal (ρ v).trace.re :=
        Finset.sum_le_sum fun j hj ↦ T.sum_queryWeight_secret_le R I lab x ρ hρ j P
          (hview j (Finset.mem_range.mp hj)) cellAt hcell carry hcarry κ hκ
    _ = n * κ * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- **Unique predecessor.** If every counted address has at most one dependency and the cell of `s`
carries the value of its dependency literally (`carryVal`), the masses of the inputs counting the
cell of a position with a secret dependency add up over the table values to at most `1 / |Y|` times
the traces: one charge per call for all ranks at once. -/
theorem sum_queryWeight_unique_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carryVal : D → Pos → Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, carryVal (T.cell s v) s' = v s')
    (huniq : ∀ i p z s, cellAt i p = some z → T.addr z = some s → (T.deps s).card ≤ 1) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  refine T.sum_queryWeight_secret_le R I lab x ρ hρ j P hview cellAt hcell
    (fun z s' ↦ {carryVal z s'}) (fun s v s' hs' ↦ ?_) _ (fun i p z s hz ha ↦ ?_)
  · rw [Finset.mem_singleton, hcarry s v s' hs']
  · simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul]
    calc ((T.deps s).card : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹
        ≤ 1 * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast huniq i p z s hz ha
      _ = (Fintype.card Y : ℝ≥0∞)⁻¹ := one_mul _

/-- **Unique predecessor, on average over the uniform table**: from initial states of trace at
most `1`, the mass is at most `1 / |Y|`. -/
theorem avg_queryWeight_unique_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carryVal : D → Pos → Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, carryVal (T.cell s v) s' = v s')
    (huniq : ∀ i p z s, cellAt i p = some z → T.addr z = some s → (T.deps s).card ≤ 1) :
    (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
        ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have hc0 : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htr : ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ Fintype.card (Pos → Y) := by
    calc ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ ∑ _v : Pos → Y, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun v _ ↦ hρ1 v
      _ = Fintype.card (Pos → Y) := by simp
  calc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
        ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j
      ≤ (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
          ((Fintype.card Y : ℝ≥0∞)⁻¹ * Fintype.card (Pos → Y)) := by
        gcongr
        exact (T.sum_queryWeight_unique_le R I lab x ρ hρ j P hview cellAt hcell carryVal hcarry
          huniq).trans (by gcongr)
    _ = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hc0 hct, mul_one]

end RankedTable

end leanSphincs.QuantumGame.Stopped

end
