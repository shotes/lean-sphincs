module

public import Proof.Qrpm.Assembly.LiveRows
public import Proof.Quantum.Stopped.RecordFresh

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Live

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Kronecker ENNReal

section lifting
variable {A B E : Type} [Fintype A] [DecidableEq A]

theorem unit_proj (f : Set A) :
    setProj {a : Unit × A | a.2 ∈ f} = (1 : Matrix Unit Unit ℂ) ⊗ₖ setProj f := by
  ext ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩
  by_cases h : a = b <;> simp [setProj, h]
  by_cases hb : b ∈ f <;> simp [hb]

theorem unit_gram (T : Matrix A A ℂ) (f g : Set A) (c : ℂ)
    (h : (T * setProj f)ᴴ * (T * setProj f) = c • setProj g) :
    let L := (1 : Matrix Unit Unit ℂ) ⊗ₖ T
    let W := setProj {a : Unit × A | a.2 ∈ f}
    (L * W)ᴴ * (L * W) = c • setProj {a : Unit × A | a.2 ∈ g} := by
  dsimp only
  rw [unit_proj, unit_proj, ← mul_kronecker_mul, conjTranspose_kronecker,
    ← mul_kronecker_mul, h, kronecker_smul, Matrix.mul_one, conjTranspose_one, Matrix.mul_one]

variable [Fintype E] [DecidableEq E]

theorem fixes (f : Set A) {ρ : Matrix (A × E) (A × E) ℂ}
    (h : QuerySupportedOn Prod.fst f ρ) : (MatrixMap.conj (setProj f)).amplify E ρ = ρ := by
  have he : setProj f ⊗ₖ (1 : Matrix E E ℂ) = setProj {a : A × E | a.1 ∈ f} := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h₁ : a = b <;> by_cases h₂ : i = j <;>
      simp [setProj, h₁, h₂]
    by_cases hb : b ∈ f <;> simp [hb]
  rw [MatrixMap.amplify_conj, MatrixMap.conj_apply, he, conjTranspose_setProj]
  ext i j
  rw [setProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h₀ : ρ i j = 0
  · simp [h₀]
  · obtain ⟨hi,hj⟩ := h i j h₀
    simp [hi,hj]

variable [Fintype B] [DecidableEq B]

theorem diag_relabel (e : A ≃ B) (S : Set B) (ρ : Matrix A A ℂ) :
    diagMass S ((SubInstrument.relabel e).branch () ρ) = diagMass (e ⁻¹' S) ρ := by
  rw [SubInstrument.relabel_branch_apply, diagMass, diagMass, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : e i ∈ S <;> simp [h]

end lifting

section occupancy
variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] {x : X} {u : M → Option Z → M} {r : Option Z × M}
  {s t : HwReg X Z M}

/-- A K read updates neither the compressed nor the hardwired K' database. -/
theorem rates_eq (h : readKrausK x u r t s ≠ 0) : rates t = rates s := by
  unfold readKrausK at h
  have hw := congrArg Prod.fst (clsKraus_ne_zero_cls h).2
  change t.2.1 = s.2.1 at hw
  rw [rates, rates, hw]
  obtain ⟨⟨_, _, _⟩, _⟩ := t
  obtain ⟨⟨_, _, _⟩, _⟩ := s
  have hm := clsKraus_ne_zero h
  obtain ⟨_, hk⟩ := one_kronecker_ne_zero hm
  obtain ⟨_, rfl⟩ := kronecker_one_ne_zero hk
  rfl

/-- A K' read updates neither the compressed nor the hardwired H database. -/
theorem caps_eq (h : readKrausK' x u r t s ≠ 0) : caps t = caps s := by
  unfold readKrausK' at h
  have hw := congrArg Prod.fst (clsKraus_ne_zero_cls h).2
  change t.2.1 = s.2.1 at hw
  rw [caps, caps, hw]
  obtain ⟨⟨_, _, _⟩, _⟩ := t
  obtain ⟨⟨_, _, _⟩, _⟩ := s
  have hm := clsKraus_ne_zero h
  obtain ⟨rfl, _⟩ := one_kronecker_ne_zero hm
  rfl

end occupancy

end leanSphincs.QuantumGame.Qrpm.Live
