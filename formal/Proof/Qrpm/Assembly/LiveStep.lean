module

public import Proof.Qrpm.Assembly.LiveFrame
public import Proof.Qrpm.Assembly.MaskGram
public import Proof.Qrpm.Assembly.MaskTrace

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Live

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Classical Kronecker ENNReal ComplexOrder

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]
  [Nonempty X] [Nonempty Z]

abbrev State (X Z S M : Type) := HwReg X Z (Finset S × M)

private theorem branch_mass (m₀ : Finset S × M) (c : HwRead X Z (Finset S × M))
    (r : c.Result) (bad : Set (State X Z S M))
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M)) :
    diagMass {a | a.2 ∈ bad}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr c))) E e).branch r) ρ.matrix) =
    diagMass {a : (Unit × State X Z S M) × E | a.1.2 ∈ bad}
      ((MatrixMap.conj (hwReadKraus c r)).amplify E
        ((SubInstrument.relabel (queryEquivIn e (State X Z S M))).branch () ρ.matrix)) := by
  have he := queryStep_branch_apply (R := runtimeR m₀) (A := B)
    (.inl (.inl (.inr c))) E e r ρ.matrix
  erw [DSubInstrument.branch_frame_apply] at he
  have hs : ((runtimeR m₀).step (.inl (.inl (.inr c)))).branch r =
      MatrixMap.conj (hwReadKraus c r) :=
    spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r
  erw [hs] at he
  have hm := diag_relabel (queryEquivOut Unit (State X Z S M) E) {a | a.2 ∈ bad}
    ((MatrixMap.conj (hwReadKraus c r)).amplify E
      ((SubInstrument.relabel (queryEquivIn e (State X Z S M))).branch () ρ.matrix))
  exact (congrArg (diagMass {a : (Unit × E) × State X Z S M | a.2 ∈ bad}) he).trans hm

/-- A good input support can depend on the live compressed databases. The
target test may depend on the answer but its truth must be preserved by that
branch; no conditioning on a basis measurement of the workspace is required. -/
theorem downstream (m₀ : Finset S × M) (c : HwRead X Z (Finset S × M))
    (result : Z → (Finset S × M) → c.Result) (b : Bool) (x : X) (u : (Finset S × M) → Option Z → Finset S × M)
    (hstep : ∀ z m, hwReadKraus c (result z m) = (1 : Matrix Unit Unit ℂ) ⊗ₖ step b x u (some z,m))
    (bad : Z → Set (State X Z S M))
    (hp : ∀ z m t s, step b x u (some z,m) t s ≠ 0 → (t ∈ bad z ↔ s ∈ bad z))
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh b x s} ρ.matrix) (n : ℕ)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → (Finset.univ.filter (fun z ↦ a.2 ∈ bad z)).card ≤ n) :
    ∑ z, ∑ m, diagMass {a | a.2 ∈ bad z}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr c))) E e).branch (result z m)) ρ.matrix) ≤
        (n : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  let d := queryEquivIn e (State X Z S M)
  let σ := (SubInstrument.relabel d).branch () ρ.matrix
  let T := fun z m ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ step b x u (some z,m)
  let f := {a : Unit × State X Z S M | Fresh b x a.2}
  have hσ : σ.PosSemidef := (SubInstrument.relabel d).posSemidef_branch_apply () ρ.posSemidef
  have hs : QuerySupportedOn Prod.fst f σ := by
    refine (hf.branch_relabel d).imp fun a ha ↦ ?_
    obtain ⟨v,rfl⟩ := d.surjective a
    rw [Function.comp_apply, Equiv.symm_apply_apply] at ha
    exact ha
  have he : σ.trace = ρ.matrix.trace := SubInstrument.trace_relabel_branch_apply d _
  rw [← he]
  refine le_trans (le_of_eq ?_) (mask_bound (T := T) (mem := fun a ↦ a.2.2.2)
    (bad := fun z ↦ {a : Unit × State X Z S M | a.2 ∈ bad z}) hσ (fixes f hs) ?_ ?_ n ?_)
  · refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    apply (branch_mass m₀ c (result z m) (bad z) E e ρ).trans
    rw [hstep]
    rfl
  · intro z m
    have hg := unit_gram _ _ _ _ (gram b x u z m)
    exact hg
  · rintro z m ⟨_,t⟩ ⟨_,s⟩ h
    exact hp z m t s (one_kronecker_ne_zero h).2
  · rintro a _ ⟨j,hj⟩
    obtain ⟨v,hv⟩ := d.surjective (a,j)
    have hv' : ρ.matrix v v ≠ 0 := by
      unfold σ at hj
      rw [SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, ← hv, Equiv.symm_apply_apply] at hj
      exact hj
    have ha := congrArg (fun t ↦ t.1.2) hv
    change v.2 = a.2 at ha
    change (Finset.univ.filter (fun z ↦ a.2 ∈ bad z)).card ≤ n
    rw [← ha]
    exact hn v hv'

end leanSphincs.QuantumGame.Qrpm.Live
