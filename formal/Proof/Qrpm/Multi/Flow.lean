module

public import Proof.Qrpm.Multi.Macro
public import Proof.Qrpm.Multi.Reserve
public import Proof.Qrpm.Parallel.Layer
public import Proof.Quantum.Multi.Layer

@[expose] public section

/-!
# The six-sublayer flow of one direct layer over any forecast

One direct layer `d` of width `P` of the multi-user permutation adversary is run as the state map
`simLayer m₀ π` of the compiled six-call simulation against `runtimeR m₀`, on a hardwired register
with an arbitrary disclosed-set memory `Finset S × M` (for `n` users, the global coordinates and
the vector of inner memories). By `flow_simMacro` it is the layer-major block of six synchronized
mixed sublayers, so the bare sublayer rule of an event (`BareRule`, the pointwise fresh inequality
of §5.3) charges the whole layer **once** with `6 √P`, never once per lane:

* `simLayer_tagged`: the state map is the post-state of the tagged layer `simMacro` against the
  direct steps of `runtimeR m₀`, for every vector of signers;
* `simLayer_mass`: for one event `B` with bare rule at rate `r`, from an input of live grade `k`
  with `k + 6 P ≤ C`, `√mass_B(σ) ≤ √mass_B(ρ) + 6 √P √(r wt ρ)`;
* `simLayer_grows`: for an event family frozen at every completion of a forecast, the metered
  forecast book grows by `increment P = 6 √P` (Minkowski over the **same** completion for the
  event and the rate);
* `massEv_prim`: a framed local instrument contracts the bank of the same book.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  StaticWave.Cut
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel.Qrpm (BareRule increment block_bound)
open leanSphincs.QuantumGame.Parallel.Qrpm.Round (mixR mixSpec)
open leanSphincs.QuantumGame.Parallel.Qrpm.Schedule (layerBlock layerBlock_charge)
open leanSphincs.QuantumGame.Parallel (reg)
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] [Nonempty X] [Nonempty Z] {S M : Type} [Fintype S] [DecidableEq S] [Fintype M]
  [DecidableEq M] {P : ℕ}

/-- **The state map of one direct layer**: the compiled six-call simulation of `π` of the
serialized layer, run against the direct sponge steps of `runtimeR m₀`. -/
noncomputable def simLayer (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) :
    LayerMap (reg P (rpmReg (X × Z))) (QReg.of (Reg X Z S M)) :=
  fun d E ℓ ρ ↦ flow id (runtimeR m₀) (StaticWave.Cut.compiledMacro id (simCompiler π) d E ℓ) ρ ()

/-- The state map is the post-state of the tagged lane-major layer, for every vector of
signers. -/
theorem simLayer_tagged {n : ℕ} (m₀ : Finset S × M) (sgn : Fin n → Req → Resp)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) (ρ : SubState (A × QReg.of (Reg X Z S M))) :
    ((runtimeOf (directOf id (runtimeR (X := X) (Z := Z) m₀)) sgn).run₂ .instruments
        (simMacro π d E ℓ)).post ρ () = simLayer m₀ π d E ℓ ρ := by
  rw [run₂_simMacro_runtimeR (S := S) (M := M) m₀ sgn π d E ℓ]
  exact (flow_simMacro m₀ π d E ℓ ρ).symm

/-- The layer does not increase the weight. -/
theorem wt_simLayer (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg)
    {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) (ρ : SubState (A × QReg.of (Reg X Z S M))) :
    wt (simLayer m₀ π d E ℓ ρ) ≤ wt ρ :=
  wt_flow id (runtimeR m₀) _ ρ ()

theorem reserve_six (r w u : ℝ≥0∞) :
    reserve u (P * r * w) w ((6 : ℕ) : ℝ≥0∞) 0 =
      u ^ (2⁻¹ : ℝ) + increment P * (r * w) ^ (2⁻¹ : ℝ) := by
  rw [reserve, zero_mul, add_zero, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← mul_assoc, Nat.cast_ofNat]
  rfl

open scoped Classical in
/-- **One event through one whole layer.** The bare sublayer rule at rate `r` and live grades
`≤ k` with `k + 6 P ≤ C` charge the six sublayers together: `6 √P √(r wt ρ)`. -/
theorem simLayer_mass {C : ℕ} {B : Set (Reg X Z S M)} {r : ℝ≥0∞} (hb : BareRule P C B r)
    (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) (ρ : SubState (A × QReg.of (Reg X Z S M))) {k : ℕ}
    (hk : k + 6 * P ≤ C)
    (hg : QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic k) ρ.matrix) :
    mass B (simLayer m₀ π d E ℓ ρ) ^ (2⁻¹ : ℝ) ≤
      mass B ρ ^ (2⁻¹ : ℝ) + increment P * (r * wt ρ) ^ (2⁻¹ : ℝ) := by
  let disabled : (mixSpec X Z S M P).Port → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have h0 := layerBlock_charge (S := S) (M' := M) disabled (n := 0) (fun _ ↦ le_rfl) π d E ℓ
  have h6 := layerBlock_charge (S := S) (M' := M) (X := X) (Z := Z) (fun _ ↦ 1) (n := 1)
    (fun _ ↦ le_rfl) π d E ℓ
  simp only [mul_zero, mul_one] at h0 h6
  have e : simLayer m₀ π d E ℓ ρ = ((mixR X Z P m₀).run₂ .instruments
      (layerBlock S M π d E ℓ)).post ρ () := flow_simMacro m₀ π d E ℓ ρ
  rw [e]
  exact (block_bound (mixR X Z P m₀) (hwProjector B) (fun a ↦ dbGrade a.1) disabled P C (P * r)
    (BareRule.frame m₀ hb (disabled := disabled) fun _ ↦ Nat.one_ne_zero)
    (layerBlock S M π d E ℓ) ρ h0 h6 hk hg).trans_eq (reserve_six _ _ _)

variable {n : ℕ} {V : Type} [Fintype V] {C H Q : Type} (T : Tapes n V) (res : (Q → ℕ) → T.Res)
  (seen : H → Fin n → Multiset V) (B : H → (Fin n → Multiset V) → Set (Reg X Z S M))
  (rt : (Fin n → Multiset V) → ℝ≥0∞)
  (valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Q → ℕ) → SubState (A × QReg.of (Reg X Z S M)) → Prop)
  (verify fixed fee : ℝ≥0∞)

/-- **The layer over any forecast.** With the bare rule of the event at every completion, the
event frozen during the layer, the metered forecast book grows by `6 √P`: the per-completion
estimates recombine by Minkowski under the common completion of event and rate. -/
theorem simLayer_grows {Cl : ℕ} (hb : ∀ g e, BareRule P Cl (B g e) (rt e)) (m₀ : Finset S × M)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) (g : H) (cap : Q → ℕ)
    (ρ : SubState (A × QReg.of (Reg X Z S M))) {k : ℕ} (hk : k + 6 * P ≤ Cl)
    (hg : QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic k) ρ.matrix) :
    (meterTape T res seen (massEv B) rt valid verify fixed fee).Grows (increment P) g cap ρ
      (simLayer m₀ π d E ℓ ρ) := by
  have h36 : increment P = ((36 : ℝ≥0∞) * P) ^ (2⁻¹ : ℝ) := by
    rw [increment, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [show (36 : ℝ≥0∞) = 6 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  rw [h36]
  refine meterTape_grows T res seen (massEv B) rt valid verify fixed fee _ (wt_simLayer m₀ π d E ℓ ρ)
    fun e ↦ (simLayer_mass (hb g e) m₀ π d E ℓ ρ hk hg).trans_eq ?_
  rw [h36, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  rfl

/-- **Local instruments** contract the bank of the forecast book of an event family. -/
theorem massEv_prim {A : QReg} (o : LocalSig.instruments.{0}.Op A) (g : H) (cap : Q → ℕ)
    (ρ : SubState (A × QReg.of (Reg X Z S M))) :
    (∑' b, (meterTape T res seen (massEv B) rt valid verify fixed fee).bank
        (A := LocalSig.instruments.next o b) g cap
        (((LocalSig.Interp.instruments o).frame (QReg.of (Reg X Z S M))).post ρ b)) ≤
      (meterTape T res seen (massEv B) rt valid verify fixed fee).bank g cap ρ :=
  meterTape_prim T res seen (massEv B) rt valid verify fixed fee _ g cap ρ
    fun e ↦ mass_frame (B g e) ρ o

end leanSphincs.QuantumGame.Multi.Qrpm

end
