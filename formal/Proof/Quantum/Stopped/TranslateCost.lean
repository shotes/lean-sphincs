module

public import Proof.Quantum.Stopped.Translate

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly IPFunctor

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B : QReg} {α : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (sg : Answer (tmplSpec X Z S D M good)) (v : (s : S) → D s)
  (κ : (recHwSpec X Z S M).Port → ℕ)

theorem cost_framed {m : Req} {n : ℕ} (E : QReg) (e : A ≃ U × E)
    (h : IFreeM.IsChargeBound (realizeT v (sg m A)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (framed sg m E e)) (portCharge κ) n := by
  unfold framed
  rw [realizeT_bind₂]
  refine FreeM₂.isChargeBound_bind (n₂ := 0) h fun r ↦ ?_
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩

/-- A single ledger works for the direct, classical, and combined grades. No maximum-depth
replacement of a stopped branch and no assumption of success on a signing call. -/
theorem cost_template {d c q s : ℕ}
    (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ m B, IFreeM.IsChargeBound (realizeT v (sg m B)) (portCharge κ) c)
    (x : QComp (spec (wires ports X Z)) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (realizeT v (template ports sg x)) (portCharge κ) (d*q + c*s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b)⟩
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have h1 : 1 ≤ q := hq.1
      have h2 := hd i
      have eq : d * q = d * (q - 1) + d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h2.trans (by omega), fun b ↦ ?_⟩
      refine (ih b.down (hq.2 b) (hs.2 b)).mono ?_
      change d * (q - 1) + c * s ≤ d * q + c * s - κ (.inl (.inl (.inl (ports i))))
      omega
    | sign m =>
      change IFreeM.IsChargeBound (realizeT v ((framed sg m E e).bind fun r ↦
        template ports sg (k r))) _ _
      erw [realizeT_bind₂]
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := d * q + c * (s - 1))
        (cost_framed sg v κ E e (hc m A)) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

theorem cost_logged {d c q s : ℕ}
    (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ m B, IFreeM.IsChargeBound (realizeT v (sg m B)) (portCharge κ) c)
    {a : Adversary (wires ports X Z)} (ha : Bounded a q s) (pk : PK) :
    IFreeM.IsChargeBound (realizeT v (template ports sg (logged (a pk))))
      (portCharge κ) (d*q + c*s) :=
  cost_template ports sg v κ hd hc _ (charge_logSigns _ [] (ha pk).1) (charge_logSigns _ [] (ha pk).2)

end leanSphincs.QuantumGame.Stopped
