module

public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# The shadow ledger event in a prepared world

The ledger facts of `ShadowLedger` from `Pruning.Prepared π p P T y f t` alone: the one-call
exposure (`predicted_access_prepared`, at geometric grade `2^72`) and the initial state
(`initial_not_bad_prepared`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
open GraphRuntime.Staged.Pruning (Store Prepared)

variable {M : Type} {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word} {T : Table}
  {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z} {j : @Journal p.params}

section access

open scoped Classical
open StaticWave.Cut

variable [Fintype M] [DecidableEq M]

/-- **One sponge call in a prepared world**, at geometric grade at most `2^72`. -/
theorem predicted_access_prepared (h : Prepared π p P T y f t)
    (m₀ : Finset (@Joint.Coord p.params) × M)
    (i : SpongePort) {A : QReg} (E : QReg) (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Store p M)) (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ)
    (hg : letI := p.params;
      QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π (material p P T) y f a.2)
        (Set.Iic (2^72)) ρ.matrix) :
    letI := p.params;
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ bad (M := M) π p P T y f t j d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ bad (M := M) π p P T y f t j d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  predicted_access_bad_grade72 h.perm m₀ i E e ρ d n hg

end access

/-- **Initially not bad in a prepared world**: databases supported on the static registry are
outside the ledger event, for every disclosure, actual hardwire and memory. -/
theorem initial_not_bad_prepared (h : Prepared π p P T y f t) {D : DbReg X Z}
    (h1 : letI := p.params; ∀ z, (D.1 z).isSome →
      z ∈ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2)
    (h2 : letI := p.params; ∀ x, (D.2.1 x).isSome → x ∈ SkeletonMixed.trialRates (material p P T) y)
    (h3 : letI := p.params; ∀ x, (D.2.2 x).isSome →
      x ∈ SkeletonMixed.trialXis (material p P T) y π t.2.1)
    (W : Hw X Z) (m : Finset (@Joint.Coord p.params) × M)
    (d : Multiset (@Security.ForsPrice.View p.params)) :
    (D, W, m) ∉ bad (M := M) π p P T y f t j d :=
  initial_not_bad h.sep h.apart h1 h2 h3 W m d

end leanSphincs.QuantumGame.Qrpm.Book

end
