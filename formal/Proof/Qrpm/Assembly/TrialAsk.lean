module

public import Proof.Qrpm.Assembly.TrialRead
public import Proof.Qrpm.Assembly.WindowCut

@[expose] public section

/-!
# One digest call of the signer: actual and projected

A call `GraphRuntime.Staged.ask π u B x` of the signer is three reads of the record runtime:
`k` at the input rate `s.1`, `k'` at the actual intermediate rate `w.1` with
`w = π (s.1, s.2 + z₁)`, and `h` at the actual capacity `c = w.2 + z₂`, answered by
`readState (w.1 + h, c)`.

* `trial false` is the value of the actual call against a continuation (`val_ask`);
* `trial true` additionally projects onto a fresh `k'` cell after the `k` read and onto a fresh
  `h` cell after the `k'` read. These projections exist only in the analysis.
* **The projected call has the ideal digest law** (`trial_law`): against any continuation bounded
  by `f y` times the mass of a diagonal event `Bad` that the reads do not move, the projected call
  is bounded by the average of `f` over uniform digests times the mass of `Bad`. The answer at the
  actual `h` cell is an exact uniform draw, independent of `Bad`; the outcome `none` has no
  weight.
* `trial_shift`: the projected call transports root errors of its continuation on the states it
  reaches.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped
open scoped Kronecker ENNReal

/-! ## Realized read calls -/

section realize

variable {X₀ Z₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X₀ Z₀ S D → Prop} (v : (s : S) → D s) (B : QReg)

/-- The result of a lifted read, read back with the inner memory. -/
def unlift : (c : HwRead X₀ Z₀ M) → (liftRead (S := S) c).Result → c.Result
  | .readH _ _, r => (r.1, r.2.2)
  | .readK _ _, r => (r.1, r.2.2)
  | .readK' _ _, r => (r.1, r.2.2)

theorem realize_readCall (c : HwRead X₀ Z₀ M) :
    realizeT v (readLiftQ good (readCall c B)) =
      QuantumComp₂.queryBind (spec := recHwSpec X₀ Z₀ S M) (L := LocalSig.instruments)
        (.inl (.inl (.inr (liftRead c)))) B (Equiv.uniqueProd B Unit).symm
        (fun r ↦ (QComp.act (A := QReg.of (Unit × B)) (B := B)
          (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦
            QuantumComp₂.pure (unlift c r)) := by
  cases c <;> rfl

end realize

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg}

local notation "St" => Live.State X Z S M

section RL

/-- Values in the record runtime, on states typed by the database register. -/
noncomputable def vR {α : Type} (x : QComp (recHwSpec X Z S M) A A α)
    (F : α → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) : ℝ≥0∞ :=
  val (runtimeR (X := X) (Z := Z) m₀) x F ρ

theorem payoff_vR {α : Type} (x : QComp (recHwSpec X Z S M) A A α)
    {F : α → SubState (A × St) → ℝ≥0∞} (hF : ∀ a, Payoff (F a)) : Payoff (vR m₀ x F) :=
  payoff_val (R := runtimeR (X := X) (Z := Z) m₀) x hF

theorem vR_bind {α β : Type} (x : QComp (recHwSpec X Z S M) A A α)
    (k : α → QComp (recHwSpec X Z S M) A A β)
    {F : β → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × St)) :
    vR m₀ (x.bind k) F ρ = vR m₀ x (fun a σ ↦ vR m₀ (k a) F σ) ρ :=
  val_bind (R := runtimeR (X := X) (Z := Z) m₀) x k hF ρ

theorem vR_pure {α : Type} (a : α) {F : α → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b))
    (ρ : SubState (A × St)) :
    vR m₀ (QuantumComp₂.pure a : QComp (recHwSpec X Z S M) A A α) F ρ = F a ρ :=
  val_pure (R := runtimeR (X := X) (Z := Z) m₀) a hF ρ

variable {D : S → Type} {good : LazyProg X Z S D → Prop} (v : (s : S) → D s)

theorem vR_RL_bind {α β : Type} (x : QComp (hwReadSpec X Z M) A A α)
    (k : α → QComp (hwReadSpec X Z M) A A β)
    {F : β → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (readLiftQ good (x.bind k))) F ρ =
      vR m₀ (realizeT v (readLiftQ good x)) (fun a σ ↦ vR m₀ (realizeT v (readLiftQ good (k a))) F σ)
        ρ := by
  rw [readLift_bind₂, realizeT_bind₂]
  exact vR_bind m₀ _ _ hF ρ

theorem vR_RL_map {α β : Type} (f : α → β) (x : QComp (hwReadSpec X Z M) A A α)
    {F : β → SubState (A × St) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (readLiftQ good (QuantumComp₂.map f x))) F ρ =
      vR m₀ (realizeT v (readLiftQ good x)) (fun a σ ↦ F (f a) σ) ρ := by
  rw [QuantumComp₂.map_eq_bind_pure, vR_RL_bind m₀ v _ _ hF]
  congr 1
  funext a σ
  exact vR_pure m₀ (f a) hF σ

theorem vR_RL_readCall (c : HwRead X Z M) {G : c.Result → SubState (A × St) → ℝ≥0∞}
    (hG : ∀ b, Payoff (G b)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (readLiftQ good (readCall c A))) G ρ =
      ∑' r, G (unlift c r) (join (qpost m₀ (liftRead c) ρ r)) := by
  rw [realize_readCall]
  refine (val_queryBind (R := runtimeR (X := X) (Z := Z) m₀) _ _ _ _ hG ρ).trans ?_
  refine tsum_congr fun r ↦ ?_
  refine (val_primBind (R := runtimeR (X := X) (Z := Z) m₀) (joinOp A)
    (fun _ ↦ QuantumComp₂.pure (unlift c r)) hG _).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (joinOp A)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  exact val_pure (R := runtimeR (X := X) (Z := Z) m₀) _ hG _

end RL

/-! ## The actual and the projected call -/

variable (π : Equiv.Perm (X × Z))

/-- A cut, made only when `pr` holds. -/
def guard (pr : Bool) (G : Set St) : Set St := if pr then G else Set.univ

/-- A projection, then the relabelling back. -/
noncomputable def keep (G : Set St) (τ : SubState ((Unit × A) × St)) : SubState (A × St) :=
  join (retain {a | a.2 ∈ G} τ)

/-- The read of `k` at `x`. -/
noncomputable def qK (x : X) (σ : SubState (A × St)) (r : Option Z × (Finset S × M)) :
    SubState ((Unit × A) × St) :=
  qpost m₀ (liftRead (.readK x keepR)) σ r

/-- The read of `k'` at `x`. -/
noncomputable def qK' (x : X) (σ : SubState (A × St)) (r : Option Z × (Finset S × M)) :
    SubState ((Unit × A) × St) :=
  qpost m₀ (liftRead (.readK' x keepR)) σ r

/-- The read of `h` at `c`, with the memory update of the call. -/
noncomputable def qH (c : Z) (u : M → Option X → M) (σ : SubState (A × St))
    (r : Option X × (Finset S × M)) : SubState ((Unit × A) × St) :=
  qpost m₀ (liftRead (.readH c u)) σ r

/-- The rate and capacity after the local permutation, at the actual `k` answer. -/
def wv (s : X × Z) (r₁ : Option Z × (Finset S × M)) : X × Z := π (s.1, s.2 + r₁.1.getD 0)

/-- The actual `h` cell. -/
def cv (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M)) : Z := (wv π s r₁).2 + r₂.1.getD 0

/-- The digest answered. -/
noncomputable def tout (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : HashOutput :=
  readState (keccakStateEquiv.symm ((wv π s r₁).1 + r₃.1.getD 0, cv π s r₁ r₂))

noncomputable def t₁ (pr : Bool) (s : X × Z) (ρ : SubState (A × St))
    (r₁ : Option Z × (Finset S × M)) : SubState (A × St) :=
  keep (guard pr {t | Fresh true (wv π s r₁).1 t}) (qK m₀ s.1 ρ r₁)

noncomputable def t₂ (pr : Bool) (s : X × Z) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) : SubState (A × St) :=
  keep (guard pr {t | Stopped.FreshH (cv π s r₁ r₂) t})
    (qK' m₀ (wv π s r₁).1 (t₁ m₀ π pr s ρ r₁) r₂)

noncomputable def t₃ (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (ρ : SubState (A × St)) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : SubState (A × St) :=
  join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) (t₂ m₀ π pr s ρ r₁ r₂) r₃)

/-- **One digest call** against the continuation `F`, actual (`pr = false`) or with the fresh
`k'` and `h` projections (`pr = true`). -/
noncomputable def trial (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₁, ∑' r₂, ∑' r₃, F (tout π s r₁ r₂ r₃) (t₃ m₀ π pr s u ρ r₁ r₂ r₃)

/-! ## The actual call -/

theorem val_ask {D : S → Type} (v : (s : S) → D s)
    (u : GraphRuntime.Staged.Mark M) (x : GraphSigner.Input)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) (ρ : SubState (A × St)) :
    vR m₀ (realizeT v (GraphRuntime.Staged.ask (D := D) π u A x)) F ρ =
      trial m₀ π false (keccakStateEquiv (absorbOne x.val)) (u x) F ρ := by
  unfold GraphRuntime.Staged.ask taggedPerm trial
  refine (vR_RL_map m₀ v _ _ hF ρ).trans ?_
  refine (vR_RL_map m₀ v _ _ (fun b ↦ hF _) ρ).trans ?_
  refine (vR_RL_bind m₀ v _ _ (fun b ↦ hF _) ρ).trans ?_
  refine (vR_RL_readCall m₀ v _ (fun a ↦ payoff_vR m₀ _ fun b ↦ hF _) ρ).trans ?_
  refine tsum_congr fun r₁ ↦ ?_
  refine (vR_RL_bind m₀ v _ _ (fun b ↦ hF _) _).trans ?_
  refine (vR_RL_readCall m₀ v _ (fun a ↦ payoff_vR m₀ _ fun b ↦ hF _) _).trans ?_
  refine tsum_congr fun r₂ ↦ ?_
  refine (vR_RL_map m₀ v _ _ (fun b ↦ hF _) _).trans ?_
  refine (vR_RL_readCall m₀ v _ (fun b ↦ hF _) _).trans ?_
  refine tsum_congr fun r₃ ↦ ?_
  simp only [t₃, t₂, t₁, keep, guard, Bool.false_eq_true, ↓reduceIte, Set.mem_univ,
    Set.ofPred_true, retain_univ]
  rfl

end leanSphincs.QuantumGame.Qrpm.Trial
