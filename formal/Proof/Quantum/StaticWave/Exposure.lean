module

public import Proof.Quantum.StaticWave.Forecast
public import Proof.Quantum.StaticWave.Interaction

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {X Z S M V : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {A : QReg}

abbrev Reg (X Z S M : Type) := HwReg X Z (Finset S × M)

noncomputable def mass (B : Set (Reg X Z S M)) (ρ : SubState (A × Reg X Z S M)) :=
  potential (hwProjector B) ρ.matrix

theorem mass_frame (B : Set (Reg X Z S M)) (ρ : SubState (A × Reg X Z S M))
    (o : LocalSig.instruments.{0}.Op A) :
    (∑' i, mass (A := LocalSig.instruments.next o i) B
      (((LocalSig.Interp.instruments o).frame (Reg X Z S M)).post ρ i)) ≤ mass B ρ :=
  tsum_potential_frame_le (hwProjector B) (LocalSig.Interp.instruments o) ρ.posSemidef

variable [Fintype V] [Nonempty V]

noncomputable def predicted (B : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (n : ℕ)
    (ρ : SubState (A × Reg X Z S M)) := forecast (fun d' ↦ mass (B d') ρ) d n

theorem predicted_frame (B : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (n : ℕ)
    (ρ : SubState (A × Reg X Z S M)) (o : LocalSig.instruments.{0}.Op A) :
    (∑' i, predicted (A := LocalSig.instruments.next o i) B d n
      (((LocalSig.Interp.instruments o).frame (Reg X Z S M)).post ρ i)) ≤ predicted B d n ρ := by
  unfold predicted forecast
  rw [← avg_tsum]
  exact avg_mono fun _ ↦ mass_frame _ ρ o

variable [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  (m₀ : Finset S × M) (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E)
  (ρ : SubState (A × Reg X Z S M))

noncomputable def accessed :=
  ((runtimeR m₀).queryStep (.inl (.inl (.inl i))) E e).post ρ ()

theorem mass_access_eq (B : Set (Reg X Z S M)) :
    mass (A := QReg.of (spongeIn X Z i × E)) B (accessed m₀ i E e ρ) =
      potential (hwProjector B) (MatrixMap.conj ((spongeHardwired X Z (hwEmpty X Z) m₀).U i)
        (callInput e (Reg X Z S M) ρ.matrix)) := by
  refine (potential_queryStep (runtimeR (X := X) (Z := Z) m₀) (hwProjector B)
    (.inl (.inl (.inl i))) E e () ρ.matrix).trans ?_
  exact congrArg (potential (hwProjector B)) (LinearMap.congr_fun
    (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i ()) (callInput e (Reg X Z S M) ρ.matrix))

theorem mass_access (B : Set (Reg X Z S M)) {N : ℕ} {ε : ℝ≥0∞}
    (hup : ∀ W m, UpClosed (slice B W m)) (hεtop : ε ≠ ⊤)
    (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (hg : QuerySupportedOn (fun a : A × Reg X Z S M ↦ dbGrade a.2.1) (Set.Iic N) ρ.matrix) :
    mass (A := QReg.of (spongeIn X Z i × E)) B (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      mass B ρ ^ (2⁻¹ : ℝ) + (6 * ε * wt ρ) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_potential_spongeHardwired_le B hup hεtop hε (hwEmpty X Z) m₀ i
    (posSemidef_callInput e ρ.posSemidef)
    (QuerySupportedOn.callInput (g := fun r : Reg X Z S M ↦ dbGrade r.1) hg e)
  rw [potential_callInput, trace_callInput] at h
  exact (congrArg (· ^ (2⁻¹ : ℝ)) (mass_access_eq m₀ i E e ρ B)).trans_le h

theorem predicted_access (B : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (n : ℕ)
    {N : ℕ} (ε : Multiset V → ℝ≥0∞) (hup : ∀ d' W m, UpClosed (slice (B d') W m))
    (hεtop : ∀ d', ε d' ≠ ⊤) (hε : ∀ d' W m, FreshBound (slice (B d') W m) (N + 1) (ε d'))
    (hg : QuerySupportedOn (fun a : A × Reg X Z S M ↦ dbGrade a.2.1) (Set.Iic N) ρ.matrix) :
    predicted (A := QReg.of (spongeIn X Z i × E)) B d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted B d n ρ ^ (2⁻¹ : ℝ) + (forecast (fun d' ↦ 6 * ε d') d n * wt ρ) ^ (2⁻¹ : ℝ) := by
  rw [← forecast_mul]
  exact forecast_two fun _ ↦ mass_access m₀ i E e ρ _ (hup _) (hεtop _) (hε _) hg

end leanSphincs.QuantumGame.StaticWave.Cut
