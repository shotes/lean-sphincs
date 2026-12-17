module

public import Proof.Quantum.Private.MemoTable
public import Proof.Quantum.Budget.Stop
public import Proof.Quantum.Games.Direct
public import Proof.Quantum.Games.Private

@[expose] public section

/-!
# Eager versus lazy private signing tables

A fixed game answers signing requests classically. Along every path of the logged adversary, the
branch of the run reaching an output `o` is the identity on each signing reply recorded in the log
`o.2`, and zero on any other reply. So the weight of `o` against the signer `g` is
`flag (LogFits g o.2) * memoWeight O pk a o` (`point_eq`, `lawOf_eq_tsum`): the second factor does
not depend on `g` at all. This holds for every adversary, entangled with the runtime register or
not, aborting or not, with `none` replies and repeated requests.

When the replies read a uniform private table `R` only at the request (`(h R).sign m = f m (R m)`),
averaging over `R` gives the lazy memoized sampling of the actual log (`avg_lawOf`, `avg_winOf`):
a request already in the log reuses its value, a fresh one draws a uniform value. Events may still
read the whole table at the end, the untouched entries sampled eagerly.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame.Private

open _root_.Quantum

variable {I : Type} {Rg : I → QReg}

/-- The signer gives every reply recorded in the log. -/
def LogFits (g : Req → Resp) (l : Log) : Prop := ∀ x ∈ l, g x.1 = x.2

/-- A signer read off a log: the first reply recorded for each request, `none` elsewhere. -/
def forcedSign : Log → Req → Resp
  | [], _ => none
  | (m, y) :: l, k => if k = m then y else forcedSign l k

theorem forcedSign_eq {g : Req → Resp} :
    ∀ {l : Log}, LogFits g l → ∀ x ∈ l, forcedSign l x.1 = g x.1
  | [], _, _, hx => absurd hx List.not_mem_nil
  | (m, y) :: l, hc, x, hx => by
    have hm : g m = y := hc (m, y) (by simp)
    by_cases hk : x.1 = m
    · rw [forcedSign]
      simp [hk, hm]
    · rw [forcedSign]
      simp only [hk, ↓reduceIte]
      refine forcedSign_eq (fun z hz ↦ hc z (List.mem_cons_of_mem _ hz)) x ?_
      rcases List.mem_cons.mp hx with e | e
      · exact absurd (by rw [e]) hk
      · exact e

/-- The leaf of a logged program. -/
def logLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (log : Log) :
    QuantumComp₂.Leaf B (α × Log) u :=
  ⟨l.1, (l.2, log)⟩

theorem logged_eq {A B : QReg} {α : Type} (x : QComp (spec Rg) A B α) :
    logged x = logSigns logLeaf x [] :=
  rfl

theorem prefix_logAfter {A : QReg} (c : QuantumComp.Cmd .instruments (spec Rg) A) (b : c.Resp)
    (log : Log) : log <+: logAfter c b log := by
  rcases c with _ | ⟨_ | m, _, _⟩
  · exact List.prefix_refl _
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

section Branch

variable {A₀ : Type*} [Fintype A₀] {ι κ : Type*} {B₀ : ι → Type*} [∀ i, Fintype (B₀ i)]
  {C : κ → Type*} [∀ c, Fintype (C c)]

theorem branch_bind_congr₂ (P P' : DSubInstrument A₀ ι B₀) (k k' : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c ∘ₗ P.branch i = (k' i).branch c ∘ₗ P'.branch i) :
    (P.bind k).branch c = (P'.bind k').branch c := by
  rw [DSubInstrument.branch_bind, DSubInstrument.branch_bind, MatrixMap.familyBind,
    MatrixMap.familyBind]
  simp only [h]

theorem branch_bind_eq_zero₂ (P : DSubInstrument A₀ ι B₀) (k : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c ∘ₗ P.branch i = 0) : (P.bind k).branch c = 0 := by
  rw [DSubInstrument.branch_bind, MatrixMap.familyBind]
  simp only [h]
  exact MatrixMap.familySum_zero

end Branch

theorem branch_reply_frame_of_ne {A E : QReg} (e : A ≃ U × E) {y r : Resp} (h : r ≠ y)
    (D : QReg) : ((reply e y).frame D).branch r = 0 := by
  have h0 : (reply e y).branch r = 0 :=
    branch_bind_eq_zero _ _ r fun _ ↦ SubInstrument.branch_pure_of_ne h
  rw [DSubInstrument.branch_frame_apply, h0, MatrixMap.amplify_zero]

/-- A path stays on the leaves whose log extends the current log. -/
theorem branch_logSigns_prefix (Rt : QuantumRuntime (spec Rg)) {A B : QReg} {α : Type}
    (x : IFreeM (Cmds (spec Rg)) (QuantumComp₂.Leaf B α) A) (log : Log)
    (p : Σ u, QuantumComp₂.Leaf B (α × Log) u) (hp : ¬ log <+: p.2.2.2) :
    (Rt.run .instruments (logSigns logLeaf x log)).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log with
  | pure _ l =>
    refine DSubInstrument.branch_ret_of_ne _ fun e ↦ hp ?_
    subst e
    exact List.prefix_refl log
  | liftBind _ c k ih =>
    exact branch_run_liftBind_eq_zero Rt c _ p fun b ↦
      ih b _ fun h ↦ hp ((prefix_logAfter c b log).trans h)

/-- Two signers that agree on every request of the final log give the same branch. -/
theorem branch_logSigns_agree (O : QuantumRuntime (directSpec Rg)) {g g' : Req → Resp}
    {A B : QReg} {α : Type} (x : IFreeM (Cmds (spec Rg)) (QuantumComp₂.Leaf B α) A) (log : Log)
    (p : Σ u, QuantumComp₂.Leaf B (α × Log) u) (hp : ∀ z ∈ p.2.2.2, g z.1 = g' z.1) :
    ((runtimeOf O g).run .instruments (logSigns logLeaf x log)).branch p =
      ((runtimeOf O g').run .instruments (logSigns logLeaf x log)).branch p := by
  induction x using IFreeM.inductionOn generalizing log with
  | pure _ l =>
    change ((runtimeOf O g).run .instruments (QuantumComp.pure (L := LocalSig.instruments.{0}) (logLeaf _ l log))).branch p =
      ((runtimeOf O g').run .instruments (QuantumComp.pure (L := LocalSig.instruments.{0}) (logLeaf _ l log))).branch p
    rw [QuantumRuntime.run_pure, QuantumRuntime.run_pure]
    rfl
  | liftBind _ c k ih =>
    cases c with
    | prim o =>
      change (((LocalSig.Interp.instruments o).frame O.D).bind fun b ↦
          (runtimeOf O g).run .instruments (logSigns logLeaf (k (ULift.up b)) log)).branch p =
        (((LocalSig.Interp.instruments o).frame O.D).bind fun b ↦
          (runtimeOf O g').run .instruments (logSigns logLeaf (k (ULift.up b)) log)).branch p
      exact branch_bind_congr _ _ _ p fun b ↦ ih _ _
    | query i E ℓ =>
      cases i with
      | direct i =>
        change (DSubInstrument.bind ((runtimeOf O g).queryStep (.direct i) E ℓ) fun r ↦
            (runtimeOf O g).run .instruments (logSigns logLeaf (k (ULift.up r)) log)).branch p =
          (DSubInstrument.bind ((runtimeOf O g).queryStep (.direct i) E ℓ) fun r ↦
            (runtimeOf O g').run .instruments (logSigns logLeaf (k (ULift.up r)) log)).branch p
        exact branch_bind_congr _ _ _ p fun r ↦ ih _ _
      | sign m =>
        change (DSubInstrument.bind ((runtimeOf O g).queryStep (.sign m) E ℓ) fun r ↦
            (runtimeOf O g).run .instruments
              (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p =
          (DSubInstrument.bind ((runtimeOf O g').queryStep (.sign m) E ℓ) fun r ↦
            (runtimeOf O g').run .instruments
              (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p
        rw [sign_step, sign_step]
        refine branch_bind_congr₂ _ _ _ _ p fun r ↦ ?_
        by_cases hr : log ++ [(m, r)] <+: p.2.2.2
        · have hm : g m = g' m := hp (m, r) (hr.subset (by simp))
          have h2 : ((runtimeOf O g).run .instruments
                (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p =
              ((runtimeOf O g').run .instruments
                (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p := ih _ _
          rw [hm, h2]
        · have h1 : ((runtimeOf O g).run .instruments
              (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p = 0 :=
            branch_logSigns_prefix _ _ _ p hr
          have h2 : ((runtimeOf O g').run .instruments
              (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p = 0 :=
            branch_logSigns_prefix _ _ _ p hr
          rw [h1, h2]
          exact (LinearMap.zero_comp _).trans (LinearMap.zero_comp _).symm

/-- A branch whose final log contradicts the signer has no weight. -/
theorem branch_logSigns_misfit (O : QuantumRuntime (directSpec Rg)) {g : Req → Resp}
    {A B : QReg} {α : Type} (x : IFreeM (Cmds (spec Rg)) (QuantumComp₂.Leaf B α) A)
    (p : Σ u, QuantumComp₂.Leaf B (α × Log) u) (hp : ¬ LogFits g p.2.2.2) (log : Log)
    (hlog : LogFits g log) :
    ((runtimeOf O g).run .instruments (logSigns logLeaf x log)).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log with
  | pure _ l =>
    refine DSubInstrument.branch_ret_of_ne _ fun e ↦ hp ?_
    subst e
    exact hlog
  | liftBind _ c k ih =>
    cases c with
    | prim o => exact branch_run_liftBind_eq_zero _ _ _ p fun b ↦ ih b log hlog
    | query i E ℓ =>
      cases i with
      | direct i =>
        exact branch_run_liftBind_eq_zero _ _ _ p fun b ↦ ih b log hlog
      | sign m =>
        change (DSubInstrument.bind ((runtimeOf O g).queryStep (.sign m) E ℓ) fun r ↦
            (runtimeOf O g).run .instruments
              (logSigns logLeaf (k (ULift.up r)) (log ++ [(m, r)]))).branch p = 0
        rw [sign_step]
        refine branch_bind_eq_zero₂ _ _ p fun r ↦ ?_
        by_cases hr : r = g m
        · subst hr
          have hfit : LogFits g (log ++ [(m, g m)]) := fun z hz ↦ by
            rcases List.mem_append.mp hz with e | e
            · exact hlog z e
            · rw [List.mem_singleton.mp e]
          have h1 : ((runtimeOf O g).run .instruments
              (logSigns logLeaf (k (ULift.up (g m))) (log ++ [(m, g m)]))).branch p = 0 :=
            ih _ _ hfit
          rw [h1]
          exact LinearMap.zero_comp _
        · have h0 : ((reply ℓ (g m)).frame O.D).branch r = 0 := branch_reply_frame_of_ne ℓ hr _
          rw [h0]
          exact LinearMap.comp_zero _

/-- The weight of the output `o` when the adversary `x` runs against `O` and the signer `g`. -/
noncomputable def point (O : QuantumRuntime (directSpec Rg)) (g : Req → Resp)
    (x : QComp (spec Rg) U U F) (o : Output) : ℝ≥0∞ :=
  ENNReal.ofReal ((((runtimeOf O g).run₂ .instruments (logged x)).branch o
    ((SubState.basis ()).prod O.init).matrix).trace.re)

/-- The weight of `o` with every signing reply forced to the one in its log. It does not depend on
the honest signer. -/
noncomputable def memoWeight (O : QuantumRuntime (directSpec Rg)) (pk : PK) (a : Adversary Rg)
    (o : Output) : ℝ≥0∞ :=
  point O (forcedSign o.2) (a pk) o

theorem lawOf_apply (O : QuantumRuntime (directSpec Rg)) (h : Honest) (a : Adversary Rg)
    (S : Set Output) : lawOf O h a S = ∑' o, point O h.sign (a h.pk) o * S.indicator 1 o := by
  let : MeasurableSpace Output := ⊤
  exact DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top

theorem point_agree (O : QuantumRuntime (directSpec Rg)) {g g' : Req → Resp}
    (x : QComp (spec Rg) U U F) {o : Output} (h : ∀ z ∈ o.2, g z.1 = g' z.1) :
    point O g x o = point O g' x o := by
  unfold point
  rw [QuantumRuntime.branch_run₂, QuantumRuntime.branch_run₂, logged_eq,
    branch_logSigns_agree O x [] ⟨U, rfl, o⟩ h]
  rfl

theorem point_misfit (O : QuantumRuntime (directSpec Rg)) {g : Req → Resp}
    (x : QComp (spec Rg) U U F) {o : Output} (h : ¬ LogFits g o.2) : point O g x o = 0 := by
  unfold point
  rw [QuantumRuntime.branch_run₂, logged_eq,
    branch_logSigns_misfit O x ⟨U, rfl, o⟩ h [] fun _ hz ↦ absurd hz List.not_mem_nil]
  show ENNReal.ofReal (Matrix.trace (0 : Matrix (Unit × O.D) (Unit × O.D) ℂ)).re = 0
  simp

/-- **Log weighting.** The signer enters the weight of an output only through its log. -/
theorem point_eq (O : QuantumRuntime (directSpec Rg)) (g : Req → Resp)
    (x : QComp (spec Rg) U U F) (o : Output) :
    point O g x o = flag (LogFits g o.2) * point O (forcedSign o.2) x o := by
  by_cases hc : LogFits g o.2
  · rw [flag_true hc, one_mul]
    exact point_agree O x fun z hz ↦ (forcedSign_eq hc z hz).symm
  · rw [flag_false hc, zero_mul]
    exact point_misfit O x hc

theorem lawOf_eq_tsum (O : QuantumRuntime (directSpec Rg)) (h : Honest) (a : Adversary Rg)
    (S : Set Output) :
    lawOf O h a S = ∑' o, S.indicator 1 o * flag (LogFits h.sign o.2) * memoWeight O h.pk a o := by
  rw [lawOf_apply]
  refine tsum_congr fun o ↦ ?_
  rw [point_eq, memoWeight]
  ring

theorem lawOf_singleton (O : QuantumRuntime (directSpec Rg)) (h : Honest) (a : Adversary Rg)
    (o : Output) : lawOf O h a {o} = flag (LogFits h.sign o.2) * memoWeight O h.pk a o := by
  rw [lawOf_apply, tsum_eq_single o fun o' ho' ↦ by simp [ho'], point_eq, memoWeight]
  simp

theorem avg_tsum_memo {T Ω : Type} [Fintype T] (G : T → Ω → ℝ≥0∞) :
    avg (fun t ↦ ∑' o, G t o) = ∑' o, avg fun t ↦ G t o := by
  simp only [avg]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left]

variable [Fintype Req] [Fintype Word]

/-- **Eager versus lazy private table.** Averaging the law of any adversary over a uniform private
table `R`, read by the signer only at the request, is the log weighting against the lazy memoized
sampling of the log. The event may depend on the table, read at the end. -/
theorem avg_lawOf {h : Bases → Honest} {pk : PK} {f : Req → Word → Resp}
    (hpk : ∀ R, (h R).pk = pk) (hsign : ∀ R m, (h R).sign m = f m (R m))
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) (S : Bases → Set Output) :
    avg (fun R ↦ lawOf O (h R) a (S R)) =
      ∑' o, memoWeight O pk a o * lazyMemo f (fun R ↦ (S R).indicator 1 o) (fun _ ↦ none) o.2 := by
  have e : ∀ R o, (S R).indicator 1 o * flag (LogFits (h R).sign o.2) *
      memoWeight O (h R).pk a o =
        memoWeight O pk a o * (flag (∀ x ∈ o.2, f x.1 (R x.1) = x.2) * (S R).indicator 1 o) := by
    intro R o
    have hc : LogFits (h R).sign o.2 = ∀ x ∈ o.2, f x.1 (R x.1) = x.2 := by
      simp only [LogFits, hsign]
    rw [hpk, hc]
    ring
  simp only [lawOf_eq_tsum, e]
  rw [avg_tsum_memo]
  refine tsum_congr fun o ↦ ?_
  rw [avg_mul, avg_eager_eq_lazy f (fun R ↦ (S R).indicator 1 o) o.2]

/-- The lazy form of the winning mass, for a verifier that may read the table. -/
theorem avg_winOf {h : Bases → Honest} {pk : PK} {f : Req → Word → Resp}
    (hpk : ∀ R, (h R).pk = pk) (hsign : ∀ R m, (h R).sign m = f m (R m))
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) :
    avg (fun R ↦ winOf O (h R) a) =
      ∑' o, memoWeight O pk a o *
        lazyMemo f (fun R ↦ {o | wins (h R) o}.indicator 1 o) (fun _ ↦ none) o.2 :=
  avg_lawOf hpk hsign O a fun R ↦ {o | wins (h R) o}

/-- With a verifier independent of the table, the winning mass is fully lazy. -/
theorem avg_winOf_const {h : Bases → Honest} {pk : PK} {f : Req → Word → Resp}
    {v : F → Bool} (hpk : ∀ R, (h R).pk = pk) (hsign : ∀ R m, (h R).sign m = f m (R m))
    (hv : ∀ R, (h R).verify = v) (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) :
    avg (fun R ↦ winOf O (h R) a) =
      ∑' o, flag (v o.1 = true ∧ fresh o) * memoWeight O pk a o *
        lazyMemo f (fun _ ↦ 1) (fun _ ↦ none) o.2 := by
  rw [avg_winOf hpk hsign]
  refine tsum_congr fun o ↦ ?_
  have hw : ∀ R, {o | wins (h R) o}.indicator (1 : Output → ℝ≥0∞) o =
      flag (v o.1 = true ∧ fresh o) := fun R ↦ by
    by_cases ho : v o.1 = true ∧ fresh o
    · rw [flag_true ho, Set.indicator_of_mem (by simpa [wins, hv] using ho)]
      rfl
    · rw [flag_false ho, Set.indicator_of_notMem (by simpa [wins, hv] using ho)]
  simp only [hw]
  rw [lazyMemo_const]
  ring

end leanSphincs.QuantumGame.Private
