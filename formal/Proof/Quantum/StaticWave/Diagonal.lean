module

public import Proof.Quantum.StaticWave.Exposure

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker Classical

variable {X Z S M V : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {A : QReg}
  (B : Set (Reg X Z S M)) (ρ : SubState (A × Reg X Z S M))

theorem mass_matrix : (1 : Matrix A A ℂ) ⊗ₖ hwProjector B = setProj {a : A × Reg X Z S M | a.2 ∈ B} := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases hab : a = b <;> by_cases hxy : x = y <;>
    simp [kroneckerMap_apply, hwProjector, labelProjector, setProj, Set.indicator, hab, hxy]

theorem mass_diag : mass B ρ = diagMass {a | a.2 ∈ B} ρ.matrix := by
  rw [mass, potential, MatrixMap.amplifyLeft_conj, mass_matrix, MatrixMap.trace_conj_apply,
    conjTranspose_setProj, setProj_mul_self, ofReal_trace_setProj_mul _ ρ.posSemidef]

theorem mass_le_wt : mass B ρ ≤ wt ρ := by
  rw [mass_diag]
  exact diagMass_le _ ρ.posSemidef

theorem mass_off (h : ∀ a, ρ.matrix a a ≠ 0 → a.2 ∉ B) : mass B ρ = 0 := by
  rw [mass_diag, diagMass]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : ρ.matrix a a = 0
  · simp [Set.indicator, ha]
  · simp [Set.indicator, h a ha]

theorem mass_subset {C : Set (Reg X Z S M)} (h : B ⊆ C) : mass B ρ ≤ mass C ρ := by
  rw [mass_diag, mass_diag]
  exact diagMass_mono (Set.preimage_mono (f := Prod.snd) h) ρ.matrix

theorem mass_retain (G : Set (A × Reg X Z S M)) : mass B (retain G ρ) ≤ mass B ρ := by
  rw [mass_diag, mass_diag, diagMass, diagMass]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ G <;> simp [Set.indicator, retain, MatrixMap.conj_apply,
    setProj, diagonal_mul, mul_diagonal, ha]

variable [Fintype V] [Nonempty V]

theorem predicted_zero (C : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (n : ℕ)
    (h : ∀ a, ρ.matrix a a ≠ 0 → ∀ v, a.2 ∉ C v) : predicted C d n ρ = 0 := by
  refine (avg_congr (g := fun _ : Fin n → V ↦ 0) ?_).trans (avg_const _)
  exact fun _ ↦ mass_off _ ρ (fun a ha ↦ h a ha _)

theorem predicted_drop (C : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (n : ℕ)
    (G : Set (A × Reg X Z S M)) : predicted C d n (retain G ρ) ≤ predicted C d n ρ :=
  avg_mono fun _ ↦ mass_retain _ ρ G

theorem predicted_current {C : Multiset V → Set (Reg X Z S M)} (hC : ∀ d d', d ≤ d' → C d ⊆ C d')
    (d : Multiset V) (n : ℕ) : mass (C d) ρ ≤ predicted C d n ρ :=
  forecast_le (φ := fun t ↦ mass (C t) ρ) (fun _ _ h ↦ mass_subset _ ρ (hC _ _ h))

end leanSphincs.QuantumGame.StaticWave.Cut
