module

public import Proof.Qrpm.Assembly.TrialReserve

@[expose] public section

/-!
# The guarded stopped scan and its reserve

`scanG κ₀ bs G ρ` runs the stopped scan of digest calls over the candidates `bs`, the call at a
candidate guarded by `G₁ κ`, `G₂ κ`, where the history `κ` is updated by every call with its
input and its measured `k` and `k'` answers (`upd`). Guards can therefore avoid every cell
recorded earlier, including by the earlier calls of the same scan.

* `scanG_univ`: with `univ` guards the guarded scan is the actual scan `scanV false`;
* `scanG_cut`: the guards cost at most `|bs| (√γ₁ + √γ₂)` in amplitude for every payoff
  continuation, when they miss at most `γ₁`, `γ₂` after each `k`, `k'` read;
* `scanG_claim`: the reserve through the guarded scan, for digest-transcript weights `A`;
* `scan_reserve`: **the stopped-scan reserve**: if the continuation of every transcript `tr` is
  bounded by `reserve (forecast (mass (B' tr ·)) (d + feed tr) s) (forecast ε (d + feed tr) s · wt)
  wt k err`, the scan is bounded by `reserve (forecast (mass (B ·)) d (s+1)) (forecast ε d (s+1) · wt)
  wt k (err + |bs| (√ηK + √ηK' + √ηH))`, with `B' tr v ⊆ B v`, `B` and `ε` monotone and the three
  reads of every call entering every `B' tr v` from outside only with masses `ηK, ηK', ηH`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load Base.Domination
open scoped Kronecker ENNReal ComplexOrder

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  {κ : Type} (G₁ : κ → X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
    Set (Live.State X Z S M))
  (upd : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → κ)
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

local notation "St" => Live.State X Z S M

/-- **The guarded stopped scan.** -/
noncomputable def scanG : κ → List Base → (List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) →
    SubState (A × St) → ℝ≥0∞
  | _, [], G, ρ => G [] ρ
  | h, b :: bs, G, ρ => trialG m₀ π (G₁ h) (G₂ h) (inState (inp b)) (u (inp b))
      (fun r₁ r₂ y σ ↦ if hit y then G [(b, y)] σ else
        scanG (upd h (inState (inp b)) r₁ r₂) bs (fun tr ↦ G ((b, y) :: tr)) σ) ρ

/-- **The reachable leaves of the guarded scan**: the transcript and post-state of every branch,
whether or not it has positive weight. -/
inductive Reached : κ → List Base → SubState (A × St) → List (Base × HashOutput) →
    SubState (A × St) → Prop
  | nil (h : κ) (ρ : SubState (A × St)) : Reached h [] ρ [] ρ
  | hit {h : κ} {b : Base} {bs : List Base} {ρ : SubState (A × St)}
      (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M))
      (hy : hit (tout π (inState (inp b)) r₁ r₂ r₃) = true) :
      Reached h (b :: bs) ρ [(b, tout π (inState (inp b)) r₁ r₂ r₃)]
        (g₃ m₀ π (G₁ h) (G₂ h) (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃)
  | miss {h : κ} {b : Base} {bs : List Base} {ρ : SubState (A × St)}
      {tr : List (Base × HashOutput)} {σ : SubState (A × St)}
      (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M))
      (hy : hit (tout π (inState (inp b)) r₁ r₂ r₃) = false)
      (hr : Reached (upd h (inState (inp b)) r₁ r₂) bs
        (g₃ m₀ π (G₁ h) (G₂ h) (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃) tr σ) :
      Reached h (b :: bs) ρ ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr) σ

/-- Reachable leaves of a nonempty scan start with its first candidate. -/
theorem Reached.head {h : κ} {b : Base} {bs : List Base} {ρ : SubState (A × St)}
    {tr : List (Base × HashOutput)} {σ : SubState (A × St)}
    (hr : Reached m₀ π G₁ G₂ upd inp u hit h (b :: bs) ρ tr σ) : ∃ y tr', tr = (b, y) :: tr' := by
  cases hr with
  | hit r₁ r₂ r₃ _ => exact ⟨_, [], rfl⟩
  | miss r₁ r₂ r₃ _ _ => exact ⟨_, _, rfl⟩

/-- The candidates of a reachable transcript are candidates of the scan. -/
theorem Reached.sub {h : κ} {bs : List Base} {ρ : SubState (A × St)}
    {tr : List (Base × HashOutput)} {σ : SubState (A × St)}
    (hr : Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ) : ∀ b ∈ tr.map Prod.fst, b ∈ bs := by
  induction hr with
  | nil h ρ => intro b hb; simp at hb
  | hit r₁ r₂ r₃ _ =>
    intro b' hb'
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
    rw [hb']
    exact List.mem_cons_self
  | miss r₁ r₂ r₃ _ _ ih =>
    intro b' hb'
    rcases List.mem_cons.mp hb' with he | hm
    · rw [he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih b' hm)

/-- A scan whose continuation vanishes on every reachable leaf vanishes. -/
theorem scanG_zero (bs : List Base) :
    ∀ (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)},
      (∀ tr σ, Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ → G tr σ = 0) →
        scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ = 0 := by
  induction bs with
  | nil => exact fun h G ρ hz ↦ hz [] ρ (.nil h ρ)
  | cons b bs ih =>
    intro h G ρ hz
    show trialG m₀ π (G₁ h) (G₂ h) _ _ _ ρ = 0
    unfold trialG
    refine tsum_eq_zero_iff.mpr fun r₁ ↦ tsum_eq_zero_iff.mpr fun r₂ ↦
      tsum_eq_zero_iff.mpr fun r₃ ↦ ?_
    by_cases hy : hit (tout π (inState (inp b)) r₁ r₂ r₃)
    · simp only [hy, ↓reduceIte]
      exact hz _ _ (.hit r₁ r₂ r₃ hy)
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact ih _ fun tr σ hr ↦ hz _ σ (.miss r₁ r₂ r₃ (by simpa using hy) hr)

theorem payoff_scanG (bs : List Base) :
    ∀ (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}, (∀ tr, Payoff (G tr)) →
      Payoff (scanG m₀ π G₁ G₂ upd inp u hit h bs G) := by
  induction bs with
  | nil => exact fun _ _ hG ↦ hG []
  | cons b bs ih =>
    intro h G hG
    show Payoff (fun ρ ↦ scanG m₀ π G₁ G₂ upd inp u hit h (b :: bs) G ρ)
    simp only [scanG]
    refine payoff_trialG m₀ π _ _ _ _ fun r₁ r₂ y ↦ ?_
    by_cases hy : hit y
    · simp only [hy, ↓reduceIte]
      exact hG _
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact ih _ fun tr ↦ hG _

/-- With `univ` guards the guarded scan is the actual scan. -/
theorem scanG_univ (bs : List Base) :
    ∀ (h : κ) (G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)),
      scanG m₀ π (fun _ _ _ ↦ Set.univ) (fun _ _ _ _ ↦ Set.univ) upd inp u hit h bs G ρ =
        scanV m₀ π inp u hit false bs G ρ := by
  induction bs with
  | nil => exact fun _ _ _ ↦ rfl
  | cons b bs ih =>
    intro h G ρ
    show trialG m₀ π (fun _ _ ↦ Set.univ) (fun _ _ _ ↦ Set.univ) _ _ _ ρ = trial m₀ π false _ _ _ ρ
    rw [← trialG_univ]
    unfold trialG
    simp only [ih]

/-! ## Linearity -/

theorem trialG_tsum {ι : Type} (G₁' : X × Z → Option Z × (Finset S × M) → Set St)
    (G₂' : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set St) (s : X × Z)
    (u' : X × Z → M → Option X → M)
    (F : ι → Option Z × (Finset S × M) → Option Z × (Finset S × M) → HashOutput →
      SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialG m₀ π G₁' G₂' s u' (fun r₁ r₂ y σ ↦ ∑' i, F i r₁ r₂ y σ) ρ =
      ∑' i, trialG m₀ π G₁' G₂' s u' (F i) ρ := by
  unfold trialG
  calc _ = ∑' r₁, ∑' r₂, ∑' i, ∑' r₃, F i r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁' G₂' s u' ρ r₁ r₂ r₃) :=
        tsum_congr fun r₁ ↦ tsum_congr fun r₂ ↦ tsum_comm
    _ = ∑' r₁, ∑' i, ∑' r₂, ∑' r₃, F i r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁' G₂' s u' ρ r₁ r₂ r₃) :=
        tsum_congr fun r₁ ↦ tsum_comm
    _ = _ := tsum_comm

theorem scanG_tsum {ι : Type} (bs : List Base) :
    ∀ (h : κ) (G : ι → List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)),
      scanG m₀ π G₁ G₂ upd inp u hit h bs (fun tr σ ↦ ∑' i, G i tr σ) ρ =
        ∑' i, scanG m₀ π G₁ G₂ upd inp u hit h bs (G i) ρ := by
  induction bs with
  | nil => exact fun _ _ _ ↦ rfl
  | cons b bs ih =>
    intro h G ρ
    show trialG m₀ π (G₁ h) (G₂ h) _ _ _ ρ = ∑' i, trialG m₀ π (G₁ h) (G₂ h) _ _ _ ρ
    rw [← trialG_tsum]
    congr 1
    funext r₁ r₂ y σ
    by_cases hy : hit y
    · simp only [hy, ↓reduceIte]
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact ih _ (fun i tr ↦ G i ((b, y) :: tr)) σ

/-! ## The cost of the guards -/

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- The guards miss at most `γ₁` after the `k` read and `γ₂` after the `k'` read of every call
of the scan. -/
structure Misses (T : ℕ) (bs : List Base) (γ₁ γ₂ : ℝ≥0∞) : Prop where
  k : ∀ (h : κ), ∀ b ∈ bs, ∀ σ : SubState (A × St),
    QuerySupportedOn Prod.snd {t | Fresh false (inState (inp b)).1 t} σ.matrix →
    Graded π p mat y f T σ →
      ∑' r₁, diagMass {a | a.2 ∈ G₁ h (inState (inp b)) r₁}ᶜ
        (qK m₀ (inState (inp b)).1 σ r₁).matrix ≤ γ₁ * wt σ
  k' : ∀ (h : κ), ∀ b ∈ bs, ∀ r₁ (σ : SubState (A × St)),
    QuerySupportedOn Prod.snd (G₁ h (inState (inp b)) r₁) σ.matrix → Graded π p mat y f T σ →
      ∑' r₂, diagMass {a | a.2 ∈ G₂ h (inState (inp b)) r₁ r₂}ᶜ
        (qK' m₀ (wv π (inState (inp b)) r₁).1 σ r₂).matrix ≤ γ₂ * wt σ

theorem Misses.tail {T : ℕ} {b : Base} {bs : List Base} {γ₁ γ₂ : ℝ≥0∞}
    (hm : Misses (A := A) m₀ π G₁ G₂ inp p mat y f T (b :: bs) γ₁ γ₂) :
    Misses (A := A) m₀ π G₁ G₂ inp p mat y f T bs γ₁ γ₂ :=
  ⟨fun h b' hb ↦ hm.k h b' (List.mem_cons_of_mem _ hb),
    fun h b' hb ↦ hm.k' h b' (List.mem_cons_of_mem _ hb)⟩

/-- **The guards of the whole scan cost at most `|bs| (√γ₁ + √γ₂)` in amplitude.** -/
theorem scanG_cut {T : ℕ} {γ₁ γ₂ : ℝ≥0∞} (bs : List Base) :
    ∀ (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}, (∀ tr, Payoff (G tr)) →
    ∀ {ρ : SubState (A × St)} {t : ℕ}, (cells inp bs).Nodup →
      QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix → Graded π p mat y f t ρ →
      t + 3 * bs.length ≤ T → Misses (A := A) m₀ π G₁ G₂ inp p mat y f T bs γ₁ γ₂ →
      scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
        scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ ^ (2⁻¹ : ℝ) +
          bs.length * (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)) * wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  induction bs with
  | nil =>
    intro h G _ ρ t _ _ _ _ _
    show G [] ρ ^ (2⁻¹ : ℝ) ≤ G [] ρ ^ (2⁻¹ : ℝ) + _
    rw [List.length_nil, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  | cons b bs ih =>
    intro h G hG ρ t hnd hρ hg hT hm
    set a := γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)
    set s := inState (inp b)
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : s.1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    have hlen : t + 3 + 3 * bs.length ≤ T := by
      simp only [List.length_cons] at hT
      omega
    let F₀ : HashOutput → SubState (A × St) → ℝ≥0∞ := fun y σ ↦
      if hit y then G [(b, y)] σ else scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, y) :: tr)) σ
    have hF₀ : ∀ y, Payoff (F₀ y) := fun y ↦ by
      by_cases hy : hit y
      · simp only [F₀, hy, ↓reduceIte]
        exact hG _
      · simp only [F₀, hy, Bool.false_eq_true, ↓reduceIte]
        exact payoff_scanV m₀ π inp u hit false bs fun tr ↦ hG _
    have hgT : Graded π p mat y f T ρ := graded_mono π p mat y f (by omega) hg
    have c₁ := trialG_cut m₀ π (G₁ h) (G₂ h) s (u (inp b)) (F := fun _ _ ↦ F₀)
      (fun _ _ y ↦ hF₀ y) (hm.k h b List.mem_cons_self ρ hρb hgT)
      (fun r₁ ↦ hm.k' h b List.mem_cons_self r₁ _ (supp_g₁ m₀ (G₁ h) s ρ r₁)
        (graded_mono π p mat y f (by omega) (grade_g₁ m₀ π (G₁ h) p mat y f s hg r₁)))
    rw [trialG_univ] at c₁
    have c₂ := trialG_shift m₀ π (G₁ h) (G₂ h) s (u (inp b)) (F := fun _ _ ↦ F₀)
      (G := fun r₁ r₂ y σ ↦ if hit y then G [(b, y)] σ else
        scanG m₀ π G₁ G₂ upd inp u hit (upd h s r₁ r₂) bs (fun tr ↦ G ((b, y) :: tr)) σ)
      (bs.length * a) (ρ := ρ) fun r₁ r₂ r₃ ↦ by
        by_cases hy : hit (tout π s r₁ r₂ r₃)
        · simp only [F₀, hy, ↓reduceIte]
          exact le_self_add
        · simp only [F₀, hy, Bool.false_eq_true, ↓reduceIte]
          exact ih (upd h s r₁ r₂) (G := fun tr ↦ G ((b, tout π s r₁ r₂ r₃) :: tr))
            (fun tr ↦ hG _) hnd' (freshAll_g₃ m₀ π (G₁ h) (G₂ h) s _ hb hρs r₁ r₂ r₃)
            (grade_g₃ m₀ π (G₁ h) (G₂ h) p mat y f s _ hg r₁ r₂ r₃) hlen hm.tail
    show scanV m₀ π inp u hit false (b :: bs) G ρ ^ (2⁻¹ : ℝ) ≤
      scanG m₀ π G₁ G₂ upd inp u hit h (b :: bs) G ρ ^ (2⁻¹ : ℝ) + _
    refine c₁.trans ((add_le_add c₂ le_rfl).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [a, scanG]
    ring

/-! ## The reserve -/

/-- The three reads of every call of the scan enter `E` from outside it only with masses
`ηK, ηK', ηH`, and every second guard keeps the `h` cell fresh. -/
structure Crossings (T : ℕ) (bs : List Base) (ηK ηK' ηH : ℝ≥0∞) (E : Set St) : Prop where
  fresh : ∀ (h : κ), ∀ b ∈ bs, ∀ r₁ r₂,
    G₂ h (inState (inp b)) r₁ r₂ ⊆ {t | FreshH (cv π (inState (inp b)) r₁ r₂) t}
  freshK' : ∀ (h : κ), ∀ b ∈ bs, ∀ r₁,
    G₁ h (inState (inp b)) r₁ ⊆ {t | Fresh true (wv π (inState (inp b)) r₁).1 t}
  k : ∀ b ∈ bs, CrossK (A := A) m₀ π p mat y f (inState (inp b)) T ηK E
  k' : ∀ (h : κ), ∀ b ∈ bs,
    CrossK' (A := A) m₀ π p mat y f (WG₁ (G₁ h)) (inState (inp b)) T ηK' E
  h : ∀ (h : κ), ∀ b ∈ bs, CrossH (A := A) m₀ π p mat y f (WG₂ π (G₁ h) (G₂ h)) (inState (inp b))
    (u (inp b)) T ηH E

theorem Crossings.mono {T : ℕ} {L L' : List Base} {ηK ηK' ηH : ℝ≥0∞} {E : Set St}
    (hc : Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T L ηK ηK' ηH E) (hL : ∀ b ∈ L', b ∈ L) :
    Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T L' ηK ηK' ηH E :=
  ⟨fun h b' hb ↦ hc.fresh h b' (hL b' hb), fun h b' hb ↦ hc.freshK' h b' (hL b' hb),
    fun b' hb ↦ hc.k b' (hL b' hb),
    fun h b' hb ↦ hc.k' h b' (hL b' hb), fun h b' hb ↦ hc.h h b' (hL b' hb)⟩

variable {V : Type} [Fintype V] [Nonempty V]

/-- Reachable leaves are graded by three per call. -/
theorem Reached.graded {h : κ} {bs : List Base} {ρ : SubState (A × St)}
    {tr : List (Base × HashOutput)} {σ : SubState (A × St)}
    (hr : Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ) :
    ∀ {t : ℕ}, Graded π p mat y f t ρ → Graded π p mat y f (t + 3 * bs.length) σ := by
  induction hr with
  | nil h ρ => intro t hg; simpa using hg
  | hit r₁ r₂ r₃ _ =>
    intro t hg
    exact graded_mono π p mat y f (by simp only [List.length_cons]; omega)
      (grade_g₃ m₀ π _ _ p mat y f _ _ hg r₁ r₂ r₃)
  | miss r₁ r₂ r₃ _ _ ih =>
    intro t hg
    exact graded_mono π p mat y f (by simp only [List.length_cons]; omega)
      (ih (grade_g₃ m₀ π _ _ p mat y f _ _ hg r₁ r₂ r₃))

theorem reserve_zero (k e : ℝ≥0∞) : reserve 0 0 0 k e = 0 := by
  simp [reserve, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]

theorem trLaw_zero {D Y : Type} [Fintype Y] [Nonempty Y] (hit : Y → Bool) :
    ∀ ds : List D, trLaw hit ds (fun _ ↦ 0) = 0
  | [] => rfl
  | d :: ds => by
    show (avg fun y ↦ if hit y then (0 : ℝ≥0∞) else trLaw hit ds fun _ ↦ 0) = 0
    rw [trLaw_zero hit ds]
    simp only [ite_self, avg_const]

/-- **The reserve through the guarded scan, for one whole transcript `tr₀`.** Crossing bounds are
needed only at the candidates of `tr₀`, and the continuation is bounded only on reachable leaves;
`trLaw` is the exact stopped law of the transcript (rejections, landing, exhaustion). -/
theorem scanG_claim (E : Multiset V → Set St) (e₀ : Multiset V) (n : ℕ) (c k e : ℝ≥0∞)
    {T : ℕ} {ηK ηK' ηH : ℝ≥0∞} (bs : List Base) :
    ∀ (h : κ) (tr₀ : List (Base × HashOutput))
      {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)} {t : ℕ},
      (cells inp bs).Nodup → QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix →
      Graded π p mat y f t ρ → t + 3 * bs.length ≤ T →
      ((∀ b ∈ tr₀.map Prod.fst, b ∈ bs) →
        ∀ v, Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr₀.map Prod.fst) ηK ηK' ηH (E v)) →
      (∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
        Graded π p mat y f T σ →
        G tr σ ^ (2⁻¹ : ℝ) ≤ reserve ((if tr = tr₀ then 1 else 0) * pot E e₀ n σ)
          ((if tr = tr₀ then 1 else 0) * (c * wt σ)) ((if tr = tr₀ then 1 else 0) * wt σ) k e) →
      scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ ^ (2⁻¹ : ℝ) ≤
        reserve (trLaw hit bs (fun tr ↦ if tr = tr₀ then 1 else 0) * pot E e₀ n ρ)
          (trLaw hit bs (fun tr ↦ if tr = tr₀ then 1 else 0) * (c * wt ρ))
          (trLaw hit bs (fun tr ↦ if tr = tr₀ then 1 else 0) * wt ρ) k
          (e + bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
            2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ))) := by
  let _ := p.params
  have hz0 : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  induction bs with
  | nil =>
    intro h tr₀ G ρ t _ _ hg hT _ hG
    rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact hG [] ρ (.nil h ρ) (graded_mono π p mat y f (by simpa using hT) hg)
  | cons b bs ih =>
    intro h tr₀ G ρ t hnd hρ hg hT hc hG
    set δ := ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
      2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)
    set s := inState (inp b)
    -- a transcript not starting with `b` is never reached
    by_cases hb₀ : ∃ y₀ rest, tr₀ = (b, y₀) :: rest ∧ ∀ b' ∈ tr₀.map Prod.fst, b' ∈ b :: bs
    swap
    · have hzero : scanG m₀ π G₁ G₂ upd inp u hit h (b :: bs) G ρ = 0 := by
        refine scanG_zero m₀ π G₁ G₂ upd inp u hit (b :: bs) h fun tr σ hr ↦ ?_
        obtain ⟨y', tr', rfl⟩ := hr.head
        have hsub := hr.sub
        have hne : (b, y') :: tr' ≠ tr₀ := fun he ↦ hb₀ ⟨y', tr', he.symm, he ▸ hsub⟩
        have hgT : Graded π p mat y f T σ :=
          graded_mono π p mat y f hT (hr.graded m₀ π G₁ G₂ upd inp u hit p mat y f hg)
        have hb := hG _ σ hr hgT
        rw [ite_eq_right hne, zero_mul, zero_mul, zero_mul, reserve_zero] at hb
        exact (ENNReal.rpow_eq_zero_iff.mp (le_antisymm hb zero_le)).elim
          (fun h' ↦ h'.1) (fun h' ↦ absurd h'.2 (by norm_num))
      rw [hzero, hz0]
      exact zero_le
    obtain ⟨y₀, rest, rfl, hsub⟩ := hb₀
    replace hc := hc hsub
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : s.1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    have hlen : t + 3 + 3 * bs.length ≤ T := by
      simp only [List.length_cons] at hT
      omega
    let A₀ : List (Base × HashOutput) → ℝ≥0∞ := fun tr ↦ if tr = (b, y₀) :: rest then 1 else 0
    let aw : HashOutput → ℝ≥0∞ := fun y ↦
      if hit y then A₀ [(b, y)] else trLaw hit bs fun tr ↦ A₀ ((b, y) :: tr)
    have hbmem : b ∈ ((b, y₀) :: rest).map Prod.fst := List.mem_cons_self
    have key := call_reserve m₀ π p mat y f (G₁ h) (G₂ h) s (u (inp b)) aw E e₀ n c k
      (e + bs.length * δ) ((hc e₀).freshK' h b hbmem) ((hc e₀).fresh h b hbmem)
      (fun v ↦ (hc v).k b hbmem) (fun v ↦ (hc v).k' h b hbmem)
      (fun v ↦ (hc v).h h b hbmem) (t := t) (by omega) hρb hg
      (F := fun r₁ r₂ y σ ↦ if hit y then G [(b, y)] σ else
        scanG m₀ π G₁ G₂ upd inp u hit (upd h s r₁ r₂) bs (fun tr ↦ G ((b, y) :: tr)) σ)
      fun r₁ r₂ r₃ ↦ by
        by_cases hy : hit (tout π s r₁ r₂ r₃)
        · simp only [aw, hy, ↓reduceIte]
          refine (hG _ _ (.hit r₁ r₂ r₃ hy) (graded_mono π p mat y f (by omega)
            (grade_g₃ m₀ π (G₁ h) (G₂ h) p mat y f s _ hg r₁ r₂ r₃))).trans ?_
          exact reserve_mono le_rfl le_rfl le_rfl le_rfl le_self_add
        · simp only [aw, hy, Bool.false_eq_true, ↓reduceIte]
          have hy' : hit (tout π s r₁ r₂ r₃) = false := by simpa using hy
          by_cases hyy : tout π s r₁ r₂ r₃ = y₀
          · have e (tr : List (Base × HashOutput)) :
                (if (b, tout π s r₁ r₂ r₃) :: tr = (b, y₀) :: rest then (1 : ℝ≥0∞) else 0) =
                  if tr = rest then 1 else 0 := by
              by_cases htr : tr = rest
              · rw [ite_eq_left (by rw [hyy, htr]), ite_eq_left htr]
              · rw [ite_eq_right (fun he ↦ htr (List.cons.inj he).2), ite_eq_right htr]
            have hA : (fun tr ↦ A₀ ((b, tout π s r₁ r₂ r₃) :: tr)) =
                fun tr ↦ if tr = rest then 1 else 0 := funext e
            rw [hA]
            exact ih (upd h s r₁ r₂) rest hnd'
              (freshAll_g₃ m₀ π (G₁ h) (G₂ h) s _ hb hρs r₁ r₂ r₃)
              (grade_g₃ m₀ π (G₁ h) (G₂ h) p mat y f s _ hg r₁ r₂ r₃) hlen
              (fun _ v ↦ Crossings.mono m₀ π G₁ G₂ inp u p mat y f (hc v)
                fun b' hb' ↦ List.mem_cons_of_mem _ hb')
              fun tr σ hr hσ ↦ by
                have := hG _ σ (.miss r₁ r₂ r₃ hy' hr) hσ
                rw [e] at this
                exact this
          · have e (tr : List (Base × HashOutput)) :
                (if (b, tout π s r₁ r₂ r₃) :: tr = (b, y₀) :: rest then (1 : ℝ≥0∞) else 0) = 0 :=
              ite_eq_right fun he ↦ hyy (Prod.mk.inj (List.cons.inj he).1).2
            have hA : (fun tr ↦ A₀ ((b, tout π s r₁ r₂ r₃) :: tr)) = fun _ ↦ 0 := funext e
            have hzero : scanG m₀ π G₁ G₂ upd inp u hit (upd h s r₁ r₂) bs
                (fun tr ↦ G ((b, tout π s r₁ r₂ r₃) :: tr))
                (g₃ m₀ π (G₁ h) (G₂ h) s (u (inp b)) ρ r₁ r₂ r₃) = 0 := by
              refine scanG_zero m₀ π G₁ G₂ upd inp u hit bs _ fun tr σ hr ↦ ?_
              have hb' := hG _ σ (.miss r₁ r₂ r₃ hy' hr) (graded_mono π p mat y f (by omega)
                (hr.graded m₀ π G₁ G₂ upd inp u hit p mat y f
                  (grade_g₃ m₀ π (G₁ h) (G₂ h) p mat y f s _ hg r₁ r₂ r₃)))
              rw [e, zero_mul, zero_mul, zero_mul, reserve_zero] at hb'
              exact (ENNReal.rpow_eq_zero_iff.mp (le_antisymm hb' zero_le)).elim
                (fun h' ↦ h'.1) (fun h' ↦ absurd h'.2 (by norm_num))
            rw [hA, trLaw_zero, hzero, hz0]
            exact zero_le
    have he : avg aw = trLaw hit (b :: bs) A₀ := rfl
    rw [he] at key
    refine key.trans (reserve_mono le_rfl le_rfl le_rfl le_rfl (le_of_eq ?_))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem trLaw_indicator {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (hit : Y → Bool) {ds : List D} (hds : ds.Nodup) (tr : List (D × Y)) :
    trLaw hit ds (fun tr' ↦ if tr' = tr then 1 else 0) = trajectory hit ds tr := by
  rw [← avg_grindR hit hds]
  rfl

/-- **The stopped-scan reserve.** -/
theorem scan_reserve {view : HashOutput → V} {cF : ℕ} (hfib : Fibers hit view cF)
    (B : Multiset V → Set St) (B' : List (Base × HashOutput) → Multiset V → Set St)
    (hBB : ∀ tr v, B' tr v ⊆ B v) (ε : Multiset V → ℝ≥0∞) (hε : Monotone' ε)
    (d : Multiset V) (n : ℕ) (k err : ℝ≥0∞) {T : ℕ} {ηK ηK' ηH : ℝ≥0∞} (bs : List Base) (h : κ)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)} {t : ℕ}
    (hnd : (cells inp bs).Nodup) (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hB : Monotone' (fun v ↦ mass (B v) ρ))
    (hc : ∀ tr v, (∀ b ∈ tr.map Prod.fst, b ∈ bs) →
      Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr.map Prod.fst) ηK ηK' ηH (B' tr v))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ reserve (forecast (fun v ↦ mass (B' tr v) σ) (d + disclose (kept hit view tr)) n)
        (forecast ε (d + disclose (kept hit view tr)) n * wt σ) (wt σ) k err) :
    scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (forecast (fun v ↦ mass (B v) ρ) d (n+1)) (forecast ε d (n+1) * wt ρ) (wt ρ) k
        (err + bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ))) := by
  have hbs : bs.Nodup := List.Nodup.of_map _ hnd
  have hsplit : scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ =
      ∑' tr, scanG m₀ π G₁ G₂ upd inp u hit h bs (fun tr' σ ↦ if tr' = tr then G tr σ else 0) ρ := by
    rw [← scanG_tsum]
    congr 1
    funext tr' σ
    rw [tsum_eq_single tr' (fun i hi ↦ by simp [Ne.symm hi])]
    simp
  rw [hsplit]
  refine reserve_trajectory hfib hbs hB hε (d := d) (n := n) fun tr ↦ ?_
  have hcl := scanG_claim m₀ π G₁ G₂ upd inp u hit p mat y f (B' tr) (d + disclose (kept hit view tr)) n
    (forecast ε (d + disclose (kept hit view tr)) n) k err bs h tr
    (G := fun tr' σ ↦ if tr' = tr then G tr σ else 0) hnd hρ hg hT (fun hs v ↦ hc tr v hs) fun tr' σ hr hσ ↦ by
      by_cases ht : tr' = tr
      · subst ht
        simp only [↓reduceIte, one_mul]
        refine (hG tr' σ hr hσ).trans (le_of_eq ?_)
        simp only [pot, mass_diag]
      · simp only [ht, ↓reduceIte, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact zero_le
  rw [trLaw_indicator hit hbs] at hcl
  refine hcl.trans (reserve_mono ?_ le_rfl le_rfl le_rfl le_rfl)
  refine mul_le_mul_right (avg_mono fun t' ↦ ?_) _
  dsimp only
  rw [mass_diag]
  exact diagMass_mono (show {x : A × St | x.2 ∈ B' tr (d + disclose (kept hit view tr) +
    (List.ofFn t' : Multiset V))} ⊆ {x | x.2 ∈ B (d + disclose (kept hit view tr) +
      (List.ofFn t' : Multiset V))} from fun x hx ↦ hBB tr _ hx) ρ.matrix

end leanSphincs.QuantumGame.Qrpm.Trial
