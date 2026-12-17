module

public import Proof.Qrpm.Assembly.TrialScan

@[expose] public section

/-!
# The scan of an actual signing request

A request of the publishing signer first discloses its public data (a record port), then runs the
stopped digest scan `GraphSigner.search` through `GraphRuntime.Staged.ask`, then continues with the
rest of the signer. Here:

* `vR_search`: the value of the realized scan is `scanV false` over its candidates;
* `vR_fetch`: the value of a disclosure, branch by branch of the record port;
* `supp_rpost`, `grade_rpost`: the record port moves neither the databases nor the hardwired
  cells, so fresh cells stay fresh and the grade stays put.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut StaticWave.GraphSigner _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Live QuantumBridge Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State QuantumBridge.X QuantumBridge.Z S M

/-! ## The realized scan -/

section scan

variable {D : S → Type} (v : (s : S) → D s)

theorem runStage_map {α β γ : Type} (port : GraphSigner.Input → Stage X Z D M (fun _ ↦ True) A HashOutput)
    (k : β → Stage X Z D M (fun _ ↦ True) A γ) (g : α → β) (c : Calls α) :
    runStage port k (g <$> c) = runStage port (fun a ↦ k (g a)) c := by
  induction c with
  | pure a => rfl
  | call q r ih =>
    show (port q).bind (fun y ↦ runStage port k (g <$> r y)) = (port q).bind _
    exact congrArg _ (funext ih)

variable [Params] (par : PublicParameter) (d : Security.GraphView.PublicData) (msg : Message)
  (u : GraphRuntime.Staged.Mark M)

/-- **The realized stopped scan** is `scanV false` over its candidates, the continuation reading
the transcript. -/
theorem vR_search (bs : List Base) {β : Type}
    (k : List (Base × HashOutput) → QComp (GraphRuntime.Staged.Kit D M) A A β)
    {F : β → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (runStage (GraphRuntime.Staged.ask π u A) k (search par d msg bs))) F ρ =
      scanV m₀ π (digestInput par d msg) u digestLands false bs
        (fun tr σ ↦ vR m₀ (realizeT v (k tr)) F σ) ρ := by
  induction bs generalizing k ρ with
  | nil => rfl
  | cons b bs ih =>
    show vR m₀ (realizeT v ((GraphRuntime.Staged.ask π u A (digestInput par d msg b)).bind fun y ↦
      runStage (GraphRuntime.Staged.ask π u A) k
        (if digestLands y then .pure [(b, y)] else ((b, y) :: ·) <$> search par d msg bs))) F ρ = _
    rw [realizeT_bind₂]
    refine (vR_bind m₀ _ _ hF ρ).trans ?_
    refine (val_ask m₀ π v u _ (fun y ↦ payoff_vR m₀ _ hF) ρ).trans ?_
    simp only [scanV, inState]
    congr 1
    funext y σ
    by_cases h : digestLands y
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [runStage_map]
      exact ih _ σ

end scan

/-! ## Disclosures -/

section record

variable {X₀ Z₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [AddCommGroup X₀] [AddCommGroup Z₀] [Nonempty X₀] [Nonempty Z₀]

local notation "Sg" => Live.State X₀ Z₀ S M

/-- The held register beside the record port. -/
def rsplitR (T : Finset S) (B : QReg) : B ≃ (recHwSpec X₀ Z₀ S M).In (.inr T) × B :=
  (Equiv.uniqueProd B Unit).symm

/-- The post-state of a record port. -/
noncomputable def rpost (T : Finset S) (σ : SubState (A × Sg)) (r : Finset S × M) :
    SubState ((Unit × A) × Sg) :=
  ((runtimeR (X := X₀) (Z := Z₀) m₀).queryStep (.inr T) A (rsplitR T A)).post σ r

theorem rpost_matrix (T : Finset S) (σ : SubState (A × Sg)) (r : Finset S × M) :
    (rpost m₀ T σ r).matrix =
      (SubInstrument.relabel (queryEquivOut Unit Sg A)).branch ()
        ((MatrixMap.conj (recKraus (X := X₀) (Z := Z₀) T r)).amplify A
          ((SubInstrument.relabel (queryEquivIn ((Equiv.uniqueProd A Unit).symm : A ≃ Unit × A) Sg)).branch () σ.matrix)) := by
  refine (queryStep_branch_apply (R := runtimeR (X := X₀) (Z := Z₀) m₀) (.inr T) A (rsplitR (M := M) T A) r
    σ.matrix).trans ?_
  erw [DSubInstrument.branch_frame_apply, recStep_branch (X := X₀) (Z := Z₀) (M := M) T r]
  rfl

theorem kraus_rec {T : Finset S} {r : Finset S × M} {t s : Sg}
    (h : recKraus (X := X₀) (Z := Z₀) T r ((), t) ((), s) ≠ 0) : t.1 = s.1 ∧ t.2.1 = s.2.1 := by
  simp only [recKraus] at h
  have h₁ := (one_kronecker_ne_zero h).2
  have h₂ := clsKraus_ne_zero h₁
  have h₃ := (clsKraus_ne_zero_cls h₁).2
  have h₄ := congrArg Prod.fst h₃
  refine ⟨?_, h₄⟩
  have h₂' : (1 : Matrix (DbReg X₀ Z₀) (DbReg X₀ Z₀) ℂ) t.1 s.1 ≠ 0 := h₂
  by_contra hne
  simp only [Matrix.one_apply, hne, ↓reduceIte, ne_eq, not_true_eq_false] at h₂'

/-- The record port keeps every support that reads only the databases and hardwired cells. -/
theorem supp_rpost (T : Finset S) (r : Finset S × M) {Q : Set Sg}
    (hQ : ∀ t s : Sg, t.1 = s.1 → t.2.1 = s.2.1 → s ∈ Q → t ∈ Q) {σ : SubState (A × Sg)}
    (hσ : QuerySupportedOn Prod.snd Q σ.matrix) :
    QuerySupportedOn Prod.snd Q (rpost m₀ T σ r).matrix := by
  rw [rpost_matrix]
  have h₁ := (hσ.branch_relabel (queryEquivIn ((Equiv.uniqueProd A Unit).symm : A ≃ Unit × A) Sg)).imp
    (q' := fun a : (Unit × Sg) × A ↦ a.1.2) (S' := Q) fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (queryEquivIn ((Equiv.uniqueProd A Unit).symm : A ≃ Unit × A) Sg).surjective a
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  have h₂ := QuerySupportedOn.amplify_fst (q := fun a : Unit × Sg ↦ a.2)
    (q' := fun a : Unit × Sg ↦ a.2) (Φ := MatrixMap.conj (recKraus (X := X₀) (Z := Z₀) T r))
    (fun σ' hσ' ↦ hσ'.conj fun ⟨u', t⟩ ⟨u, s⟩ hk hs ↦ by
      cases u; cases u'
      obtain ⟨e₁, e₂⟩ := kraus_rec hk
      exact hQ t s e₁ e₂ hs) h₁
  refine (h₂.branch_relabel (queryEquivOut Unit Sg A)).imp fun a ha ↦ ?_
  obtain ⟨_, rfl⟩ := (queryEquivOut Unit Sg A).surjective a
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha

theorem tsum_wt_rpost (T : Finset S) (σ : SubState (A × Sg)) :
    ∑' r, wt (rpost m₀ T σ r) ≤ wt σ :=
  sumPost ((runtimeR (X := X₀) (Z := Z₀) m₀).queryStep (.inr T) A (rsplitR (M := M) T A)) σ

end record

theorem freshAll_rpost (T : Finset S) (r : Finset S × M) (L : List X) {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd (FreshAll L) σ.matrix) :
    QuerySupportedOn Prod.snd (FreshAll (S := S) (M := M) L) (rpost m₀ T σ r).matrix :=
  supp_rpost m₀ T r (fun t s e₁ e₂ hs x hx ↦ by
    have h := (show ∀ x ∈ L, Fresh false x s from hs) x hx
    simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [e₁, e₂]
    exact h) hσ

section fetch

variable {D : S → Type} (v : (s : S) → D s)

theorem realize_reveal {β : Type} (T : Finset S)
    (k : RevealVals D T × (Finset S × M) → QComp (GraphRuntime.Staged.Kit D M) A A β) :
    realizeT v (revealThen (fun _ ↦ True) T k) =
      QuantumComp₂.queryBind (spec := recHwSpec X Z S M) (L := LocalSig.instruments)
        (.inr T) A (Equiv.uniqueProd A Unit).symm
        (fun r ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
          (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
            realizeT v (k (restrictTo T v, r))) := rfl

/-- **A disclosure**, branch by branch of the record port. -/
theorem vR_fetch {α β : Type} (g : Fetch D α) (k : α → QComp (GraphRuntime.Staged.Kit D M) A A β)
    {F : β → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (g.next k)) F ρ =
      ∑' r, vR m₀ (realizeT v (k (g.get v))) F (join (rpost m₀ g.need ρ r)) := by
  unfold Fetch.next vR
  rw [realize_reveal]
  refine (val_queryBind (R := runtimeR (X := X) (Z := Z) m₀) _ _ _ _ hF ρ).trans ?_
  refine tsum_congr fun r ↦ ?_
  refine (val_primBind (R := runtimeR (X := X) (Z := Z) m₀) (joinOp A)
    (fun _ ↦ realizeT v (k (g.get v))) hF _).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (joinOp A)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  rfl

end fetch
theorem grade_rpost (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
    (T : Finset S) (r : Finset S × M) {t : ℕ} {σ : SubState (A × St)}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) σ.matrix) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) (rpost m₀ T σ r).matrix := by
  let _ := p.params
  exact Prior.Growth.query (FullPrior.growth (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y)
    (hwK' mat π (keys f).1 (keys f).2 y) m₀) (.inr T) A (rsplitR (M := M) T A) r h

end leanSphincs.QuantumGame.Qrpm.Trial
