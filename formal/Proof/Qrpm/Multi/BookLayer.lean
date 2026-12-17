module

public import Proof.Qrpm.Multi.BookBase
public import Proof.Qrpm.Multi.Flow

@[expose] public section

/-!
# Local instruments and direct layers keep the joint book

The `prim` and `layer` laws of the metered induction (`MeterRules`) for the joint book `bookₙ`.

**Validity.** A framed local instrument and the direct layer `simLayer m₀ π` (the compiled
six-call simulation of one source layer, no signing request) keep every decompressed support
(`KeepsJ`), hence the book state `StateJ` of the common store (safe shared register, no
decompressed `⊥`, the triple sector `Inv3`, the page event); the record and the context are
untouched. The global grade is kept by an instrument and raised by at most one per sponge call
(`gradedJ_flow`), so a layer of `6 P` calls is paid from the physical room `6 P (h + 1) → 6 P h`.

**Bank.** An instrument contracts the bank at every completion. A layer is the six synchronized
sublayers; with the pointwise fresh step at `B7` (`bareRule_bad7ₙ`: one rate `price6ₙ d` for
the whole layer, injective public words) at every completion and the live grade read off the room,
the forecast bank grows by `6 √P` (`simLayer_grows`), once per layer, never once per lane.

* `bookₙ_prim`, `bookₙ_layer`: the two laws, for every forecast `Tp` and residual map.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly StaticWave.Cut Spec Private StaticWave StaticWave.GraphSigner
  leanSphincs.Security leanSphincs.QuantumGame.Qrpm Pages
open leanSphincs.QuantumGame.Stopped (wires)
open leanSphincs.QuantumGame.Qrpm.Paths (Round JointKey)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel (reg)
open leanSphincs.QuantumGame.Parallel.Qrpm (increment)
open Qrom.Assembly.Trial (Supp DSupp)
open scoped ENNReal Classical

/-! ## Supports kept by local instruments and direct layers -/

section keep

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- Every decompressed support of `ρ` is one of `σ`. -/
def KeepsJ {A B : QReg} (ρ : SubState (A × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M)))
    (σ : SubState (B × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))) : Prop :=
  ∀ G : Set (Reg QuantumBridge.X QuantumBridge.Z S M), DSupp G ρ.matrix → DSupp G σ.matrix

/-- **A framed local instrument keeps every decompressed support.** -/
theorem keepsJ_prim {A : QReg} (o : LocalSig.instruments.{0}.Op A)
    (ρ : SubState (A × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M)))
    (b : LocalSig.instruments.Outcome o) :
    KeepsJ (B := LocalSig.instruments.next o b) ρ
      (((LocalSig.Interp.instruments o).frame
        (QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))).post ρ b) :=
  fun _ h ↦ Qrom.Assembly.Trial.dsupp_dframe _ b h

/-- **A direct layer keeps every decompressed support.** -/
theorem keepsJ_simLayer {P : ℕ} (m₀ : Finset S × M)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    (ρ : SubState (A × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))) :
    KeepsJ ρ (simLayer m₀ π d E ℓ ρ) := fun G hG ↦
  flow_preserve id (runtimeR m₀) (Q := fun σ ↦ DSupp G σ) (fun _ hf ↦ DSupp.tsum hf)
    (fun _ b _ h ↦ Qrom.Assembly.Trial.dsupp_dframe _ b h)
    (fun i E e _ h ↦ Qrom.Assembly.Trial.dsupp_post_sponge m₀ G i E e () h) _
    (StaticWave.Cut.compiledMacro_charge_signing id (simCompiler π) d E ℓ) ρ hG

variable {n : ℕ} {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile}
  {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
  {f : JointKey} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
  {B : Triple.Registry QuantumBridge.X QuantumBridge.Z}

/-- **The book state survives** every step keeping all decompressed supports. -/
theorem stateJ_of_keepsJ {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call} {D D' : QReg}
    {ρ : SubState (D × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))}
    {σ : SubState (D' × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))}
    (h : StateJ π p A T y f t B bs L ρ) (hk : KeepsJ ρ σ) : StateJ π p A T y f t B bs L σ := by
  have hw {Q : Set (Reg QuantumBridge.X QuantumBridge.Z S M)}
      (hQ : ∀ s s' : Reg QuantumBridge.X QuantumBridge.Z S M, s.2.1 = s'.2.1 → s ∈ Q → s' ∈ Q)
      (hρ : Supp Q ρ.matrix) : Supp Q σ.matrix :=
    have hQ' : ∀ s s' : Reg QuantumBridge.X QuantumBridge.Z S M, s.2 = s'.2 → s ∈ Q → s' ∈ Q :=
      fun s s' e ↦ hQ s s' (congrArg Prod.fst e)
    (Qrom.Assembly.Trial.dsupp_iff_supp hQ' _).mp
      (hk _ ((Qrom.Assembly.Trial.dsupp_iff_supp hQ' _).mpr hρ))
  refine ⟨hw (fun s s' e hs ↦ ?_) h.safe, hk _ h.total, ⟨?_, hw (fun s s' e hs ↦ ?_) h.fixed.2⟩,
    hk _ h.reads⟩
  · change SafeJ π p A T y f bs s'.2.1
    rw [← e]
    exact hs
  · have hd : DSupp (Triple.secSet3 _ B t) ρ.matrix :=
      (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext h.fixed.1)
    exact congrArg SubState.matrix
      ((Qrom.Assembly.Trial.ecut_eq_iff (Triple.secSet3 _ B t) σ).mpr (hk _ hd))
  · change DeployTrial.OffW B s'.2.1
    rw [← e]
    exact hs

/-- **A framed local instrument keeps the global grade.** -/
theorem gradedJ_prim {D : QReg} (o : LocalSig.instruments.{0}.Op D)
    {ρ : SubState (D × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))}
    (b : LocalSig.instruments.Outcome o) {m : ℕ} (h : GradedJ π p A T y f m ρ) :
    GradedJ π p A T y f m (B := LocalSig.instruments.next o b)
      (((LocalSig.Interp.instruments o).frame
        (QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))).post ρ b) := by
  unfold GradedJ at h ⊢
  rw [DSubInstrument.matrix_post]
  erw [DSubInstrument.branch_frame_apply]
  exact h.amplify_snd (q := fun s : Reg QuantumBridge.X QuantumBridge.Z S M ↦
    gradeJ π p A T y f s) _

/-- **A program of `k` sponge calls without signing requests raises the global grade by at most
`k`.** -/
theorem gradedJ_flow (m₀ : Finset S × M) {D D' : QReg}
    (x : QComp (QuantumGame.spec (wires id QuantumBridge.X QuantumBridge.Z)) D D' Unit) {k m : ℕ}
    (hs : IFreeM.IsChargeBound x (QuantumGame.charge QuantumGame.signing) 0)
    (hd : IFreeM.IsChargeBound x (QuantumGame.charge QuantumGame.direct) k)
    (ρ : SubState (D × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M)))
    (hρ : GradedJ π p A T y f m ρ) :
    GradedJ π p A T y f (m + k) (B := D') (flow id (runtimeR m₀) x ρ ()) := by
  induction x using QuantumComp₂.inductionOn generalizing k m with
  | pure D₀ a =>
    cases a
    unfold GradedJ at hρ ⊢
    rw [SubState.ext (flow_matrix_pure id (runtimeR m₀) ρ)]
    exact hρ.mono fun _ h ↦ le_trans h (Nat.le_add_right _ _)
  | primBind D₀ D₁ o g ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hs hd
    unfold GradedJ
    erw [flow_matrix_prim id (runtimeR m₀) o g ρ ()]
    refine QuerySupportedOn.tsum fun b ↦ ?_
    exact ih b (hs.2 (ULift.up b)) (hd.2 (ULift.up b)) _ (gradedJ_prim o b hρ)
  | queryBind D₀ D₁ i E e g ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hs hd
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 hs.1).elim
    | direct i =>
      have hk : 1 ≤ k := hd.1
      rw [show m + k = m + 1 + (k - 1) by omega]
      unfold GradedJ
      erw [flow_matrix_direct id (runtimeR m₀) i E e g ρ ()]
      refine QuerySupportedOn.tsum fun r ↦ ?_
      cases r
      refine ih () (hs.2 (ULift.up ())) (hd.2 (ULift.up ())) _ ?_
      unfold GradedJ at hρ ⊢
      erw [DSubInstrument.matrix_post]
      exact (FullPrior.growth (hwHJ π p A T y f) (hwKJ p A T y) (hwK'J π p A T y f) m₀).query
        (.inl (.inl (.inl i))) E e () hρ

/-- **Validity survives a step** keeping all supports and raising the grade by `δ`, paid from the
physical room. -/
theorem validJ_step {C c δ : ℕ} {j : Fin n → @Journal p.params} {l : Multi.Log n}
    {mo : Keyed.Memo (Keyed.Key n)} {s : ℕ} {D D' : QReg}
    {ρ : SubState (D × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))}
    {σ : SubState (D' × QReg.of (Reg QuantumBridge.X QuantumBridge.Z S M))}
    (h : ValidJ π p A T y f t B C (c + δ) j l mo s ρ) (hk : KeepsJ ρ σ)
    (hg : ∀ m, GradedJ π p A T y f m ρ → GradedJ π p A T y f (m + δ) σ) :
    ValidJ π p A T y f t B C c j l mo s σ := by
  obtain ⟨fits, L, saved, ⟨pages, m, hm, hgm⟩, st⟩ := h
  exact ⟨fits, L, saved, ⟨pages, m + δ, by omega, hg m hgm⟩, stateJ_of_keepsJ st hk⟩

end keep

/-! ## The two laws of the joint book -/

section laws

variable {M : Type} [Fintype M] [DecidableEq M] {n : ℕ}
  {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {A : Fin n → Word}
  {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X} {f : JointKey}
  {F : Hw QuantumBridge.X QuantumBridge.Z} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
  {B : Triple.Registry QuantumBridge.X QuantumBridge.Z} {P : ℕ} {Q : Type}
  (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)

/-- **The local law** (`MeterRules.prim`): a framed local instrument keeps validity at every
outcome, with the same record, context and meters, and contracts the bank. -/
theorem bookₙ_prim {D : QReg} (o : LocalSig.instruments.{0}.Op D) (j : Fin n → @Journal p.params)
    (cl : CtxJ n) (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (D × QReg.of (StoreJ p n M)))
    (hv : (bookₙ π p A T y f F t B P Tp res).valid j cl h r cap ρ) :
    let d := (LocalSig.Interp.instruments o).frame (QReg.of (StoreJ p n M))
    (∀ b, (bookₙ π p A T y f F t B P Tp res).valid (A := LocalSig.instruments.next o b) j cl h r cap
        (d.post ρ b)) ∧
      (∑' b, (bookₙ π p A T y f F t B P Tp res).bank (A := LocalSig.instruments.next o b) j cap
        (d.post ρ b)) ≤ (bookₙ π p A T y f F t B P Tp res).bank j cap ρ := by
  refine ⟨fun b ↦ ?_, massEv_prim Tp res _ _ _ _ _ _ _ o j cap ρ⟩
  rw [bookₙ_valid] at hv ⊢
  rw [← Nat.add_zero (6 * P * h)] at hv
  exact validJ_step hv (keepsJ_prim o ρ b) fun m hm ↦ gradedJ_prim o b hm

/-- **The layer law** (`MeterRules.layer`): one direct layer of width `P` moves validity from
`h + 1` to `h` remaining layers, paying `6 P` from the physical room, and the bank grows by
`6 √P` at the rate of the same forecast. Needs injective public words, the permutation good for
the short event with sparse lines, and a frozen register of at most `2^119` rows. -/
theorem bookₙ_layer (hA : Function.Injective A) (hπ : PermGood π 18) (hS : Short.SparseLines π)
    (hF : dbGrade F ≤ 2 ^ 119) (m₀ : Finset (@Coord p.params n) × (Fin n → M))
    (d : Fin P → Bool) (E : QReg) {D : QReg}
    (ℓ : D ≃ reg P (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    (j : Fin n → @Journal p.params) (cl : CtxJ n) (h r : ℕ) (cap : Q → ℕ)
    (ρ : SubState (D × QReg.of (StoreJ p n M)))
    (hv : (bookₙ π p A T y f F t B P Tp res).valid j cl (h + 1) r cap ρ) :
    (bookₙ π p A T y f F t B P Tp res).valid j cl h r cap (simLayer m₀ π d E ℓ ρ) ∧
      (bookₙ π p A T y f F t B P Tp res).Grows (increment P) j cap ρ
        (simLayer m₀ π d E ℓ ρ) := by
  rw [bookₙ_valid] at hv
  obtain ⟨m, hm, hg⟩ := hv.live.choose_spec.2.1.space
  refine ⟨?_, ?_⟩
  · rw [bookₙ_valid]
    rw [show 6 * P * (h + 1) = 6 * P * h + 6 * P by ring] at hv
    exact validJ_step hv (keepsJ_simLayer m₀ π d E ℓ ρ) fun m' hm' ↦
      gradedJ_flow m₀ _ (StaticWave.Cut.compiledMacro_charge_signing id (simCompiler π) d E ℓ)
        (sim_macro_charge_direct π d E ℓ) ρ hm'
  · refine simLayer_grows Tp res _
      (fun g e ↦ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t g e)
      _ _ _ _ _ (Cl := 2 ^ 157)
      (fun g e ↦ bareRule_bad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) (P := P)
        (T := T) (y := y) hA hπ hS hF (staticSelₙ π p A T y t) (fun i ↦ Book.visited p (g i)) e) m₀ π d E ℓ j cap ρ (k := m) ?_ ?_
    · have : 6 * P ≤ 6 * P * (h + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos h)
      omega
    · exact hg.imp fun a ha ↦ (Room.dbGrade_live_le _ _ _ a.2).trans ha

end laws

end leanSphincs.QuantumGame.Multi.Qrpm

end
