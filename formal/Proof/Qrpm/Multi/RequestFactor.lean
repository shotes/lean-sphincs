module

public import Proof.Qrpm.Multi.RequestLift
public import Proof.Qrpm.Multi.Factor
public import Proof.Qrpm.Assembly.TrialFirst

@[expose] public section

/-!
# Factorization of one user's signing request in the joint machine

User `u`'s request at message `m` with word `z` is user `u`'s scalar signer lifted along its lane
(`issueAt`). On the joint record runtime its value against any payoff continuation factors as

* the tagged disclosure of `u`'s public data (`Trial.rpost` of the need mapped along the lane),
* the joint stopped scan `Trial.scanV` of `u`'s window `window id (base z) (limit p)` at the
  lifted mark `liftMark u (us m)`: shared hardware, only `u`'s inner memory written,
* the lifted continuation of the transcript, `liftRₙ u (realizeT (restrict w u) (Trial.contR …))`,
  then the framing of the reply (`tailFₙ`).

* `vR_liftR_fetch`: the value of a lifted disclosure, branch by branch of the record port.
* `vR_liftR_search`: the value of the lifted realized scan is the joint `scanV false`.
* `request_eqₙ`: **the exact factorization** of
  `Keyed.request (oracleₙ p m₀) w (issueAt …) u m E e z`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged _root_.leanSphincs.QuantumGame.StaticWave
  _root_.leanSphincs.QuantumGame.StaticWave.Cut
  _root_.leanSphincs.QuantumGame.StaticWave.GraphSigner
  _root_.leanSphincs.QuantumBridge _root_.leanSphincs.Spec _root_.leanSphincs.Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  _root_.Quantum.QuantumRuntime _root_.leanSphincs.QuantumGame.Stopped Private
open scoped ENNReal Classical

section lift

variable [Params] {n : ℕ} {M : Type} [Fintype M] [DecidableEq M] (i : Fin n)
  (m₀ : JMem n (Coord n) M) {A : QReg}
  (v : (s : Paths.Joint.Coord) → GraphSigner.Field Val s)

local notation "Stₙ" => Live.State X Z (Coord n) (Fin n → M)

/-- **The value of a lifted disclosure**: the record port of the need mapped along the lane, then
the continuation at the fetched value. -/
theorem vR_liftR_fetch {α β : Type} (g : Fetch (GraphSigner.Field Val) α)
    (k : α → QComp (Kit (GraphSigner.Field Val) M) A A β)
    {F : β → SubState (A × Stₙ) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (g.next k))) F ρ =
      ∑' r, Trial.vR m₀ (liftRₙ i (realizeT v (k (g.get v)))) F
        (Trial.join (Trial.rpost m₀ (g.need.map (lane i).emb) ρ r)) := by
  unfold Fetch.next
  rw [Trial.realize_reveal]
  show Trial.val (runtimeR (X := X) (Z := Z) m₀)
    (QuantumComp₂.queryBind (spec := recHwSpec X Z (Coord n) (Fin n → M))
      (L := LocalSig.instruments) (.inr (g.need.map (lane i).emb)) A (Equiv.uniqueProd A Unit).symm
      (fun _ ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
        (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
          liftRₙ i (realizeT v (k (g.get v))))) F ρ = _
  refine (Trial.val_queryBind (R := runtimeR (X := X) (Z := Z) m₀) _ _ _ _ hF ρ).trans ?_
  refine tsum_congr fun r ↦ ?_
  refine (Trial.val_primBind (R := runtimeR (X := X) (Z := Z) m₀) (Trial.joinOp A)
    (fun _ ↦ liftRₙ i (realizeT v (k (g.get v)))) hF _).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (Trial.joinOp A)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  rfl

variable (π : Equiv.Perm (X × Z)) (par : PublicParameter) (d : Security.GraphView.PublicData)
  (msg : Message) (mk : Mark M)

/-- **The lifted realized scan** of user `i` is the joint `scanV false` at the lifted mark. -/
theorem vR_liftR_search (bs : List Base) {β : Type}
    (k : List (Base × HashOutput) → QComp (Kit (GraphSigner.Field Val) M) A A β)
    {F : β → SubState (A × Stₙ) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (runStage (ask π mk A) k (search par d msg bs)))) F ρ =
      Trial.scanV m₀ π (digestInput par d msg) (liftMark i mk) digestLands false bs
        (fun tr σ ↦ Trial.vR m₀ (liftRₙ i (realizeT v (k tr))) F σ) ρ := by
  induction bs generalizing k ρ with
  | nil => rfl
  | cons b bs ih =>
    show Trial.vR m₀ (liftRₙ i (realizeT v ((ask π mk A (digestInput par d msg b)).bind fun y ↦
      runStage (ask π mk A) k
        (if digestLands y then .pure [(b, y)] else ((b, y) :: ·) <$> search par d msg bs)))) F ρ = _
    rw [realizeT_bind₂]
    refine (congrArg (fun z ↦ Trial.vR m₀ z F ρ) (liftRₙ_bind i _ _)).trans ?_
    refine (Trial.vR_bind m₀ _ _ hF ρ).trans ?_
    refine (vR_liftR_ask i m₀ v π mk _ (fun y ↦ Trial.payoff_vR m₀ _ hF) ρ).trans ?_
    simp only [Trial.scanV, Trial.inState]
    congr 1
    funext y σ
    by_cases h : digestLands y
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [Trial.runStage_map]
      exact ih _ σ

end lift

section request

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M) (m₀ : Fin n → M)
  (u : Fin n) (m : Req) (z : Word) {B E : QReg} (e : B ≃ U × E)

/-- The framing of the reply of user `u`'s request, then the continuation `F`. -/
noncomputable def tailFₙ (F : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞)
    (r : Resp) (σ : SubState (B × @Storeₙ p.params M n)) : ℝ≥0∞ :=
  letI := p.params
  Trial.val (oracleₙ p m₀) (liftRₙ u (realizeT (restrict w u)
    ((QComp.act (A := B) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
      QuantumComp₂.pure r : QComp (Kit (GraphSigner.Field Val) M) B (QReg.of (U × E)) Resp))) F σ

theorem payoff_tailFₙ {F : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) (r : Resp) : Payoff (tailFₙ p w m₀ u e F r) :=
  letI := p.params
  Trial.payoff_val (R := oracleₙ p m₀) _ hF

/-- The rest of user `u`'s signer after its scan, lifted along its lane. -/
noncomputable def contRₙ (tr : List (Base × HashOutput)) :
    QComp (@Machineₙ p.params M n) B B Resp :=
  letI := p.params
  liftRₙ u (realizeT (restrict w u) (Trial.contR π p (A u) (table w u) us m tr))

/-- The digest inputs of user `u`'s joint scan are the scalar ones at `u`'s restriction. -/
theorem digestInput_restrict :
    letI := p.params
    digestInput (material p (A u) (table w u)).P
      ((schedule p (A u) (table w u)).initial.get (restrict w u)) (decMessage m) =
      Trial.dinp p (A u) (table w u) (ys w u) (fs w) m := by
  let _ := p.params
  funext b
  rw [restrict_eq]
  rfl

/-- **The exact factorization of user `u`'s request** in the joint machine: the disclosure of
`u`'s public data, the joint scan of `u`'s window at the lifted mark, and the lifted rest of the
signer on the transcript. -/
theorem request_eqₙ {F : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) (ρ : SubState (B × @Storeₙ p.params M n)) :
    letI := p.params
    ∑' r, F r ((Keyed.request (oracleₙ p m₀) w (issueAt π p A w us) u m E e z).post ρ r) =
      ∑' r, Trial.scanV (∅, m₀) π
        (digestInput (material p (A u) (table w u)).P
          ((schedule p (A u) (table w u)).initial.get (restrict w u)) (decMessage m))
        (liftMark u (us m)) digestLands false (window id (base z) (limit p))
        (fun tr σ ↦ Trial.vR (∅, m₀) (contRₙ π p A w us u m tr) (tailFₙ p w m₀ u e F) σ)
        (Trial.join (Trial.rpost (∅, m₀)
          ((schedule p (A u) (table w u)).initial.need.map (lane u).emb) ρ r)) := by
  let _ := p.params
  have ht := payoff_tailFₙ p w m₀ u e hF
  change Trial.val (oracleₙ p m₀) (realizeT w (framed (fun m B ↦ liftₙ u
    (Pruning.issue π p (A u) (table w u) us z m B)) m E e)) F ρ = _
  rw [framed_liftₙ, realizeT_liftₙ]
  unfold framed
  rw [realizeT_bind₂]
  refine (congrArg (fun x ↦ Trial.val (oracleₙ p m₀) x F ρ) ((lane u).liftR_bind₂
    (realizeT (restrict w u) (Pruning.issue π p (A u) (table w u) us z m B) :
      QComp (recHwSpec X Z Paths.Joint.Coord M) B B Resp)
    fun a ↦ (realizeT (restrict w u)
      ((QComp.act (A := B) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
        QuantumComp₂.pure a : QComp (Kit (GraphSigner.Field Val) M) B (QReg.of (U × E)) Resp) :
      QComp (recHwSpec X Z Paths.Joint.Coord M) B (QReg.of (U × E)) Resp))).trans ?_
  refine (Trial.val_bind (R := oracleₙ p m₀) _ _ hF ρ).trans ?_
  change Trial.vR (∅, m₀) (liftRₙ u (realizeT (restrict w u)
    ((schedule p (A u) (table w u)).initial.next fun d ↦
      runStage (ask π (us m) B) (Trial.contR π p (A u) (table w u) us m)
        (search (material p (A u) (table w u)).P d (decMessage m)
          (window id (base z) (leanSphincs.Quantum.Truncation.scanCutoff p))))))
    (tailFₙ p w m₀ u e F) ρ = _
  refine (vR_liftR_fetch u (∅, m₀) (restrict w u) _ _ ht ρ).trans (tsum_congr fun r ↦ ?_)
  rw [Trial.scanCutoff_eq]
  exact vR_liftR_search u (∅, m₀) (restrict w u) π _ _ _ (us m) _ _ ht _

end request

end leanSphincs.QuantumGame.Multi.Qrpm
