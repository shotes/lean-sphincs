module

public import Proof.Quantum.StaticWave.Continuation
public import Proof.Qrpm.Assembly.FixedSplitQrpm
public import Proof.Qrpm.Assembly.MassLoad
public import Proof.Quantum.Selection.Rate

@[expose] public section

/-!
# Replacing the clear sets by clean windows only: a global surcharge

The pruned game makes one clear projection per *first* request of a message `m`, averaged over the
word `w`. If two clear families `G`, `G'` agree off a set of bad words `Bad m`, the pruned game
with `G` exceeds the one with `G'` by at most the bad-word mass of the messages not yet requested,
times the weight (`pruned_le_off`): a bad projection keeps at most the full weight (`Payoff`), and
every message is requested for the first time at most once (`memoBad`, `memoBad_eq_rest`).

For the clear family restricted to clean windows (`clearOff`), the bad words of `m` are those whose
window meets an exceptional label (frozen cells on the registry). Every exceptional label `(m', R)`
is in the window of at most `L` bases, and only for `m = m'` (`tsum_avg_window_le`). Hence with at
most `2^55` exceptional labels **across all messages**, indexed by (message, base), the total
surcharge is `2^55 · limit p / 2^160 · wt` (`prunedWith_clear_le`; at most `2^55 · 2^20 / 2^160 =
2^-85` for both profiles), once, with no factor of the number of requests.
-/

open IPFunctor
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

open Stopped Private _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid StaticWave StaticWave.Cut

/-! ## The generic comparison -/

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G G' : ∀ A : QReg, Req → Word → Set (A × R.D))
  (Bad : Req → Set Word)

/-- The bad-word mass of the messages not yet requested. -/
noncomputable def memoBad (t : Memo) : ℝ≥0∞ :=
  ∑' m, (t m).elim (avg fun w : Word ↦ flag (w ∈ Bad m)) fun _ ↦ 0

/-- The bad-word mass of the messages other than `m` not yet requested. -/
noncomputable def memoRest (t : Memo) (m : Req) : ℝ≥0∞ :=
  ∑' m', if m' = m then 0 else (t m').elim (avg fun w : Word ↦ flag (w ∈ Bad m')) fun _ ↦ 0

theorem memoBad_le (t : Memo) : memoBad Bad t ≤ ∑' m, avg fun w : Word ↦ flag (w ∈ Bad m) :=
  tsum_le_tsum fun m ↦ by cases t m <;> simp

theorem memoBad_update (t : Memo) (m : Req) (w : Word) :
    memoBad Bad (Function.update t m (some w)) = memoRest Bad t m := by
  refine tsum_congr fun m' ↦ ?_
  by_cases h : m' = m
  · subst h
    simp
  · simp [h]

theorem memoBad_eq_rest {t : Memo} {m : Req} (ht : t m = none) :
    memoBad Bad t = avg (fun w : Word ↦ flag (w ∈ Bad m)) + memoRest Bad t m := by
  unfold memoBad memoRest
  rw [← tsum_ite_eq m (fun _ ↦ avg fun w : Word ↦ flag (w ∈ Bad m)), ← tsum_add]
  refine tsum_congr fun m' ↦ ?_
  by_cases h : m' = m
  · subst h
    simp [ht]
  · simp [h]

/-- One instrument step of the comparison. -/
theorem tsum_post_le {J ι : Type} [Fintype J] {Y : ι → Type} [∀ i, Fintype (Y i)]
    (d : DSubInstrument J ι Y) (f f' : ∀ i, SubState (Y i) → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ i σ, f i σ ≤ f' i σ + c * Cut.wt σ) (ρ : SubState J) :
    ∑' i, f i (d.post ρ i) ≤ (∑' i, f' i (d.post ρ i)) + c * Cut.wt ρ :=
  calc _ ≤ ∑' i, (f' i (d.post ρ i) + c * Cut.wt (d.post ρ i)) :=
        tsum_le_tsum fun i ↦ h i _
    _ = (∑' i, f' i (d.post ρ i)) + c * ∑' i, Cut.wt (d.post ρ i) := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (sumPost d ρ))

variable (hW : MeasurableSet W) (hGG : ∀ A m w, w ∉ Bad m → G A m w = G' A m w)

include hW hGG in
/-- **Changing the clear sets on bad words** costs at most the bad-word mass of the messages not
yet requested, times the weight. -/
theorem pruned_le_off {A : QReg} (x : QComp (spec (wires ports X Z)) A B α) (t : Memo)
    (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G x t ρ ≤
      pruned ports R v sg suffix W G' x t ρ + memoBad Bad t * Cut.wt ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact le_self_add
  | primBind A B o k ih =>
    exact tsum_post_le ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ pruned ports R v sg suffix W G (k b) t)
      (fun b ↦ pruned ports R v sg suffix W G' (k b) t) _ (fun b σ ↦ ih b suffix t σ) ρ
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact tsum_post_le (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ pruned ports R v sg suffix W G (k r) t)
        (fun r ↦ pruned ports R v sg suffix W G' (k r) t) _ (fun r σ ↦ ih r suffix t σ) ρ
    | sign m =>
      let pay := fun (H : ∀ A : QReg, Req → Word → Set (A × R.D)) (w : Word) (t' : Memo)
          (σ : SubState (A × R.D)) ↦
        ∑' r, pruned ports R v sg suffix W H (k r) t' ((request R v sg m E e w).post σ r)
      have he (H : ∀ A : QReg, Req → Word → Set (A × R.D)) (σ : SubState (A × R.D)) :
          pruned ports R v sg suffix W H (QuantumComp₂.queryBind (.sign m) E e k) t σ =
            match t m with
            | some w => pay H w t σ
            | none => avg fun w ↦ pay H w (Function.update t m (some w)) (retain (H A m w) σ) := by
        erw [pruned.eq_4 ports R v sg suffix W H A t σ m E e (fun b ↦ k b.down)]
        cases t m <;> rfl
      have hpay (w : Word) (t' : Memo) (σ : SubState (A × R.D)) :
          pay G w t' σ ≤ pay G' w t' σ + memoBad Bad t' * Cut.wt σ :=
        tsum_post_le (request R v sg m E e w) (fun r ↦ pruned ports R v sg suffix W G (k r) t')
          (fun r ↦ pruned ports R v sg suffix W G' (k r) t') _ (fun r σ' ↦ ih r suffix t' σ') σ
      rw [he G, he G']
      cases ht : t m with
      | some w => exact hpay w t ρ
      | none =>
        dsimp only
        have hw (w : Word) : pay G w (Function.update t m (some w)) (retain (G A m w) ρ) ≤
            pay G' w (Function.update t m (some w)) (retain (G' A m w) ρ) +
              (Cut.wt ρ * memoRest Bad t m + Cut.wt ρ * flag (w ∈ Bad m)) := by
          by_cases hb : w ∈ Bad m
          · have hle : pay G w (Function.update t m (some w)) (retain (G A m w) ρ) ≤ Cut.wt ρ :=
              ((Payoff.instrument (request R v sg m E e w) _ fun r ↦
                pruned_payoff ports R v sg suffix W G hW (k r)
                  (Function.update t m (some w))).le _).trans (retain_le _ ρ)
            rw [flag_true hb, mul_one]
            exact hle.trans (le_add_left le_add_self)
          · rw [hGG A m w hb, flag_false hb, mul_zero, add_zero]
            refine (hpay w _ _).trans (add_le_add le_rfl ?_)
            rw [memoBad_update, mul_comm]
            exact mul_le_mul' (retain_le _ ρ) le_rfl
        refine (avg_mono hw).trans_eq ?_
        rw [avg_add, avg_add, avg_const, avg_mul, memoBad_eq_rest Bad ht]
        ring

end generic

/-! ## Window incidence -/

section window

theorem flag_and' (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [flag_true ⟨hP, hQ⟩, flag_true hP, flag_true hQ, one_mul]
    · rw [flag_false fun h ↦ hQ h.2, flag_false hQ, mul_zero]
  · rw [flag_false fun h ↦ hP h.1, flag_false hP, zero_mul]

theorem flag_exists_finset_le {Λ : Type} (E : Finset Λ) (P : Λ → Prop) :
    flag (∃ d ∈ E, P d) ≤ ∑ d ∈ E, flag (P d) := by
  by_cases h : ∃ d ∈ E, P d
  · obtain ⟨d, hd, hp⟩ := h
    rw [flag_true ⟨d, hd, hp⟩, ← flag_true hp]
    exact Finset.single_le_sum (f := fun d ↦ flag (P d)) (fun _ _ ↦ zero_le) hd
  · rw [flag_false h]
    exact zero_le

theorem avg_flag_mem {T : Type} [Fintype T] (s : Finset T) :
    avg (fun t : T ↦ flag (t ∈ s)) = (Fintype.card T : ℝ≥0∞)⁻¹ * s.card := by
  unfold avg
  congr 1
  calc ∑ t, flag (t ∈ s) = ∑ t ∈ s, flag (t ∈ s) :=
        (Finset.sum_subset (Finset.subset_univ s) fun t _ ht ↦ flag_false ht).symm
    _ = ∑ t ∈ s, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun t ht ↦ flag_true ht
    _ = s.card := by simp

theorem avg_finset_sum {T Λ : Type} [Fintype T] (E : Finset Λ) (f : Λ → T → ℝ≥0∞) :
    avg (fun t ↦ ∑ d ∈ E, f d t) = ∑ d ∈ E, avg (f d) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- A label of the window of `(m, b)` is a label of `m` whose base has `b` among its window
bases. -/
theorem mem_window_lab {m : Req} {b : Base} {L : ℕ} {d : Req × Base}
    (hd : d ∈ window (Prod.mk m) b L) : d.1 = m ∧ b ∈ Mass.windowBases d.2 L := by
  have h1 : d.1 = m := by
    unfold window at hd
    obtain ⟨i, _, he⟩ := List.mem_map.1 hd
    rw [← he]
  refine ⟨h1, (Mass.mem_window_iff (Prod.mk_right_injective m) d.2 b L).1 ?_⟩
  have : d = (m, d.2) := Prod.ext h1 rfl
  rw [← this]
  exact hd

/-- **The window incidence mass over all messages**: the words whose window meets `E` have total
mass at most `#E · L / 2^160`. -/
theorem tsum_avg_window_le (E : Finset (Req × Base)) (L : ℕ) :
    ∑' m : Req, avg (fun w : Word ↦ flag (∃ d ∈ window (Prod.mk m) (base w) L, d ∈ E)) ≤
      E.card * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  have hb (d : Req × Base) :
      avg (fun w : Word ↦ flag (base w ∈ Mass.windowBases d.2 L)) ≤ L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    rw [avg_equiv base (fun b ↦ flag (b ∈ Mass.windowBases d.2 L)), avg_flag_mem,
      show Fintype.card Base = 2 ^ 160 from Fintype.card_bitVec 160, mul_comm, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_le_mul' (by exact_mod_cast Mass.card_windowBases_le d.2 L) le_rfl
  have hm (m : Req) :
      avg (fun w : Word ↦ flag (∃ d ∈ window (Prod.mk m) (base w) L, d ∈ E)) ≤
        ∑ d ∈ E, flag (d.1 = m) * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    calc _ ≤ avg (fun w : Word ↦ ∑ d ∈ E, flag (d.1 = m ∧ base w ∈ Mass.windowBases d.2 L)) := by
          refine avg_mono fun w ↦ (flag_mono fun h ↦ ?_).trans (flag_exists_finset_le E _)
          obtain ⟨d, hd, hE⟩ := h
          exact ⟨d, hE, mem_window_lab hd⟩
      _ = ∑ d ∈ E, flag (d.1 = m) * avg (fun w : Word ↦ flag (base w ∈ Mass.windowBases d.2 L)) := by
          rw [avg_finset_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp only [flag_and']
          exact avg_mul _ _
      _ ≤ _ := Finset.sum_le_sum fun d _ ↦ mul_le_mul' le_rfl (hb d)
  calc _ ≤ ∑' m : Req, ∑ d ∈ E, flag (d.1 = m) * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        tsum_le_tsum hm
    _ = ∑ d ∈ E, ∑' m : Req, flag (d.1 = m) * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
    _ = ∑ d ∈ E, (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [ENNReal.tsum_mul_right]
        have : ∑' m : Req, flag (d.1 = m) = ∑' m : Req, if m = d.1 then (1 : ℝ≥0∞) else 0 :=
          tsum_congr fun m ↦ by
            by_cases h : m = d.1
            · rw [ite_eq_left h, flag_true h.symm]
            · rw [ite_eq_right h, flag_false fun e ↦ h e.symm]
        rw [this, tsum_ite_eq d.1 (fun _ ↦ (1 : ℝ≥0∞)), one_mul]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end window

/-! ## The QRPM instance -/

section qrpm

open StaticWave.Triple StaticWave.GraphSigner _root_.Quantum.Xmss.Hybrid Paths Core GraphLabels Load
  Spec GraphRuntime.Staged GraphRuntime.Staged.Pruning QuantumBridge Security

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- The words of a message whose window meets a label off which `B` is clean. -/
theorem exc_of_not_clean (B : Registry X Z) (E : Finset Lab)
    (hE : ∀ d, ¬LabOff π p P y f B d → d ∈ E) (m : Req) (w : Word)
    (hw : w ∈ {w | ¬Clean π p P y f B m w}) :
    ∃ d ∈ Stopped.window (Prod.mk m) (Stopped.base w) (Stopped.limit p), d ∈ E := by
  have hw' : ¬Clean π p P y f B m w := hw
  unfold Clean at hw'
  simp only [not_forall] at hw'
  obtain ⟨d, hd, hn⟩ := hw'
  exact ⟨d, hd, hE d hn⟩

/-- **Clean windows only, from at most `2^55` exceptional labels** (labels with a frozen cell on
`B`, all in `E`): the clear family can be replaced by its restriction to clean windows for a global
surcharge `2^55 · limit p / 2^160` times the weight. -/
theorem prunedWith_clear_le (B : Registry X Z) (E : Finset Lab)
    (hE : ∀ d, ¬LabOff π p P y f B d → d ∈ E) (hcard : E.card ≤ 2 ^ 55)
    (ρ : SubState (U × Store p M)) :
    prunedWith π p P T y f us uv m₀ b (clear π p P y f M) ρ ≤
      prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f B) ρ +
        2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹) * Cut.wt ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have hbad : memoBad (fun m ↦ {w | ¬Clean π p P y f B m w}) (fun _ ↦ none) ≤
      2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    refine (memoBad_le _ _).trans ?_
    exact (tsum_le_tsum fun m ↦ avg_mono fun w ↦
      flag_mono (exc_of_not_clean π p P y f B E hE m w)).trans
      ((tsum_avg_window_le E (Stopped.limit p)).trans
        (mul_le_mul' (by exact_mod_cast hcard) le_rfl))
  refine (pruned_le_off id (oracle p m₀) (world p T y f) (issue π p P T us)
    (judge π p P T y f uv) Won (clear π p P y f M) (clearOff M π p P y f B)
    (fun m ↦ {w | ¬Clean π p P y f B m w}) MeasurableSpace.measurableSet_top
    (fun A m w hw ↦ (clearOff_of_clean π p P y f B (not_not.1 hw)).symm)
    (user π p P T y b) (fun _ ↦ none) ρ).trans ?_
  exact add_le_add le_rfl (mul_le_mul' hbad le_rfl)

end qrpm

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
