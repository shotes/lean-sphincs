module

public import Proof.Qrpm.Assembly.RepeatPost

@[expose] public section

/-!
# A repeated digest call on its fixed page

The actual call `trial false s u` (three reads: `k` at `s.1`, `k'` at the intermediate rate,
`h` at the actual capacity) on a substate whose decompressed contents at the three physical read
locations of the answers `q = (z₁, z₂, x)` are fixed (`FixCall π s q`, no assumption on hardwired
cells: the content is the hardwired value, else the database value):

* `trial_fixed`: only the outcomes `(some z₁, ·)`, `(some z₂, ·)`, `(some x, ·)` carry weight, so
  the digest answered is `outq π s q` on every branch;
* `dsupp_t₃`: every property of the decompressed databases and hardwired cells survives;
* `trial_mass`: **every memory-blind diagonal event keeps exactly its mass** (summed over the memory
  outcomes): the reads only update the memory;
* `trial_repeat_eq`, `trial_repeat_le`: hence a continuation that pays `c` times the mass of such an
  event on the post-states pays `c` times its mass before the call.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree dsupp_zero
  eq_zero_of_dsupp_empty)
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-! ## The page of one call -/

/-- The answers of the three reads of a call: `k`, `k'`, `h`. -/
abbrev Ans := Z × Z × X

/-- The intermediate state at the answer `q.1` of `k`. -/
def wq (s : X × Z) (q : Ans) : X × Z := π (s.1, s.2 + q.1)

/-- The `h` cell read at the answers `q`. -/
def cq (s : X × Z) (q : Ans) : Z := (wq π s q).2 + q.2.1

/-- The digest answered at the answers `q`. -/
noncomputable def outq (s : X × Z) (q : Ans) : HashOutput :=
  readState (keccakStateEquiv.symm ((wq π s q).1 + q.2.2, cq π s q))

/-- **The page of a call**: the decompressed contents at the three physical read locations are the
answers `q`. -/
def FixCall (s : X × Z) (q : Ans) : Set St :=
  {t | cK s.1 t = some q.1 ∧ cK' (wq π s q).1 t = some q.2.1 ∧ cH (cq π s q) t = some q.2.2}

theorem dbFree_fixCall (s : X × Z) (q : Ans) : DbFree (FixCall (S := S) (M := M) π s q) :=
  fun t t' ht h1 h2 ↦ ⟨dbFree_cK _ (· = some q.1) t t' ht.1 h1 h2,
    dbFree_cK' _ (· = some q.2.1) t t' ht.2.1 h1 h2, dbFree_cH _ (· = some q.2.2) t t' ht.2.2 h1 h2⟩

/-- On the page, the reported answers determine the locations of the next reads. -/
theorem fix_answers {s : X × Z} {q : Ans} {t : St} (ht : t ∈ FixCall π s q)
    {r₁ r₂ : Option Z × (Finset S × M)} (h₁ : cK s.1 t = r₁.1) (h₂ : cK' (wv π s r₁).1 t = r₂.1) :
    r₁.1 = some q.1 ∧ r₂.1 = some q.2.1 ∧ wv π s r₁ = wq π s q ∧ cv π s r₁ r₂ = cq π s q := by
  have e₁ : r₁.1 = some q.1 := h₁.symm.trans ht.1
  have ew : wv π s r₁ = wq π s q := by simp only [wv, wq, e₁, Option.getD_some]
  have e₂ : r₂.1 = some q.2.1 := h₂.symm.trans (by rw [ew]; exact ht.2.1)
  refine ⟨e₁, e₂, ew, ?_⟩
  simp only [cv, cq, ew, e₂, Option.getD_some]

theorem tout_eq {s : X × Z} {q : Ans} {r₁ r₂ : Option Z × (Finset S × M)}
    {r₃ : Option X × (Finset S × M)} (h₁ : r₁.1 = some q.1) (h₂ : r₂.1 = some q.2.1)
    (h₃ : r₃.1 = some q.2.2) : tout π s r₁ r₂ r₃ = outq π s q := by
  have ew : wv π s r₁ = wq π s q := by simp only [wv, wq, h₁, Option.getD_some]
  simp only [tout, outq, cv, cq, ew, h₂, h₃, Option.getD_some]
  rfl

/-! ## The reached states -/

theorem t₁_false (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    t₁ m₀ π false s ρ r₁ = join (qK m₀ s.1 ρ r₁) := by
  simp only [t₁, keep, guard, Bool.false_eq_true, ↓reduceIte, Set.mem_univ, Set.ofPred_true,
    retain_univ]

theorem t₂_false (s : X × Z) (ρ : SubState (A × St)) (r₁ r₂ : Option Z × (Finset S × M)) :
    t₂ m₀ π false s ρ r₁ r₂ = join (qK' m₀ (wv π s r₁).1 (t₁ m₀ π false s ρ r₁) r₂) := by
  simp only [t₂, keep, guard, Bool.false_eq_true, ↓reduceIte, Set.mem_univ, Set.ofPred_true,
    retain_univ]

theorem dsupp_t₁ {G : Set St} (hG : DbFree G) (s : X × Z) {ρ : SubState (A × St)} (hρ : DSupp G ρ.matrix)
    (r₁ : Option Z × (Finset S × M)) :
    DSupp (G ∩ {t | cK s.1 t = r₁.1}) (t₁ m₀ π false s ρ r₁).matrix := by
  rw [t₁_false]
  exact dsupp_join (dsupp_readK m₀ hG s.1 (fun m o ↦ (m.1, keepR m.2 o)) r₁ hρ)

theorem dsupp_t₂ {G : Set St} (hG : DbFree G) (s : X × Z) {ρ : SubState (A × St)} (hρ : DSupp G ρ.matrix)
    (r₁ r₂ : Option Z × (Finset S × M)) :
    DSupp (G ∩ {t | cK s.1 t = r₁.1} ∩ {t | cK' (wv π s r₁).1 t = r₂.1})
      (t₂ m₀ π false s ρ r₁ r₂).matrix := by
  rw [t₂_false]
  exact dsupp_join (dsupp_readK' m₀ (hG.inter (dbFree_cK s.1 (· = r₁.1))) (wv π s r₁).1
    (fun m o ↦ (m.1, keepR m.2 o)) r₂ (dsupp_t₁ m₀ π hG s hρ r₁))

theorem dsupp_t₃' {G : Set St} (hG : DbFree G) (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : DSupp G ρ.matrix) (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M)) :
    DSupp (G ∩ {t | cK s.1 t = r₁.1} ∩ {t | cK' (wv π s r₁).1 t = r₂.1} ∩
      {t | cH (cv π s r₁ r₂) t = r₃.1}) (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix :=
  dsupp_join (dsupp_readH m₀ ((hG.inter (dbFree_cK s.1 (· = r₁.1))).inter
    (dbFree_cK' (wv π s r₁).1 (· = r₂.1))) (cv π s r₁ r₂)
    (fun m o ↦ (m.1, u ((wv π s r₁).1, cv π s r₁ r₂) m.2 o)) r₃ (dsupp_t₂ m₀ π hG s hρ r₁ r₂))

/-- **The decompressed databases and hardwired cells survive the actual call.** -/
theorem dsupp_t₃ {G : Set St} (hG : DbFree G) (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : DSupp G ρ.matrix) (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M)) :
    DSupp G (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix :=
  (dsupp_t₃' m₀ π hG s u hρ r₁ r₂ r₃).mono
    (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left))

/-- On the page, a branch carries weight only at the answers of the page. -/
theorem t₃_cases {G : Set St} (hG : DbFree G) (s : X × Z) (q : Ans) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : DSupp (G ∩ FixCall π s q) ρ.matrix) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) :
    (r₁.1 = some q.1 ∧ r₂.1 = some q.2.1 ∧ r₃.1 = some q.2.2) ∨
      (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix = 0 := by
  by_cases h : r₁.1 = some q.1 ∧ r₂.1 = some q.2.1 ∧ r₃.1 = some q.2.2
  · exact Or.inl h
  · refine Or.inr (eq_zero_of_dsupp_empty ((dsupp_t₃' m₀ π (hG.inter (dbFree_fixCall π s q)) s u hρ
      r₁ r₂ r₃).mono ?_))
    rintro t ⟨⟨⟨⟨-, ht⟩, h₁⟩, h₂⟩, h₃⟩
    obtain ⟨e₁, e₂, -, ec⟩ := fix_answers π ht h₁ h₂
    exact h ⟨e₁, e₂, h₃.symm.trans (by rw [ec]; exact ht.2.2)⟩

/-! ## Masses of memory-blind events -/

theorem diag_zero_of_dsupp_empty {D : Type} [Fintype D] [DecidableEq D] (Bad : Set St)
    {σ : Matrix (D × St) (D × St) ℂ} (h : DSupp (∅ : Set St) σ) : diagMass {a | a.2 ∈ Bad} σ = 0 := by
  rw [eq_zero_of_dsupp_empty h]
  simp [diagMass]

theorem sum_diag_qK (x : X) (v : Z) {Bad : Set St} (hB : MemBlind Bad) {σ : SubState (A × St)}
    (hσ : DSupp {t | cK x t = some v} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ Bad} (join (qK m₀ x σ r)).matrix = diagMass {a | a.2 ∈ Bad} σ.matrix := by
  simp only [diag_join_snd]
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single (some v)]
  · rw [← sum_diag_mem_bad Bad σ.matrix]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact diag_qpost_mem m₀ (.readK x fun m o ↦ (m.1, keepR m.2 o)) (some v, m)
      {t | cK x t = some v} m (m.1, keepR m.2 (some v)) (readKrausK_fix m x _ v) hB hσ
  · intro o _ ho
    refine Finset.sum_eq_zero fun m _ ↦ diag_zero_of_dsupp_empty Bad ?_
    refine (dsupp_readK m₀ (dbFree_cK x (· = some v)) x (fun m o ↦ (m.1, keepR m.2 o)) (o, m) hσ).mono ?_
    rintro t ⟨h₁, h₂⟩
    exact ho (h₂.symm.trans h₁)
  · simp

theorem sum_diag_qK' (x : X) (v : Z) {Bad : Set St} (hB : MemBlind Bad) {σ : SubState (A × St)}
    (hσ : DSupp {t | cK' x t = some v} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ Bad} (join (qK' m₀ x σ r)).matrix =
      diagMass {a | a.2 ∈ Bad} σ.matrix := by
  simp only [diag_join_snd]
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single (some v)]
  · rw [← sum_diag_mem_bad Bad σ.matrix]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact diag_qpost_mem m₀ (.readK' x fun m o ↦ (m.1, keepR m.2 o)) (some v, m)
      {t | cK' x t = some v} m (m.1, keepR m.2 (some v)) (readKrausK'_fix m x _ v) hB hσ
  · intro o _ ho
    refine Finset.sum_eq_zero fun m _ ↦ diag_zero_of_dsupp_empty Bad ?_
    refine (dsupp_readK' m₀ (dbFree_cK' x (· = some v)) x (fun m o ↦ (m.1, keepR m.2 o)) (o, m)
      hσ).mono ?_
    rintro t ⟨h₁, h₂⟩
    exact ho (h₂.symm.trans h₁)
  · simp

theorem sum_diag_qH (z : Z) (v : X) (w : M → Option X → M) {Bad : Set St} (hB : MemBlind Bad)
    {σ : SubState (A × St)} (hσ : DSupp {t | cH z t = some v} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ Bad} (join (qH m₀ z w σ r)).matrix =
      diagMass {a | a.2 ∈ Bad} σ.matrix := by
  simp only [diag_join_snd]
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single (some v)]
  · rw [← sum_diag_mem_bad Bad σ.matrix]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact diag_qpost_mem m₀ (.readH z fun m o ↦ (m.1, w m.2 o)) (some v, m)
      {t | cH z t = some v} m (m.1, w m.2 (some v)) (readKrausH_fix m z _ v) hB hσ
  · intro o _ ho
    refine Finset.sum_eq_zero fun m _ ↦ diag_zero_of_dsupp_empty Bad ?_
    refine (dsupp_readH m₀ (dbFree_cH z (· = some v)) z (fun m o ↦ (m.1, w m.2 o)) (o, m)
      hσ).mono ?_
    rintro t ⟨h₁, h₂⟩
    exact ho (h₂.symm.trans h₁)
  · simp

theorem fix_wv {s : X × Z} {q : Ans} {t : St} (ht : t ∈ FixCall π s q)
    {r₁ : Option Z × (Finset S × M)} (h₁ : cK s.1 t = r₁.1) : wv π s r₁ = wq π s q := by
  have e₁ : r₁.1 = some q.1 := h₁.symm.trans ht.1
  simp only [wv, wq, e₁, Option.getD_some]

/-- **A repeated call keeps the mass of every memory-blind event**, summed over its outcomes. -/
theorem trial_mass (s : X × Z) (q : Ans) (u : X × Z → M → Option X → M) {Bad : Set St}
    (hB : MemBlind Bad) {ρ : SubState (A × St)} (hρ : DSupp (FixCall π s q) ρ.matrix) :
    ∑' r₁, ∑' r₂, ∑' r₃, diagMass {a | a.2 ∈ Bad} (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix =
      diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  have hd₁ : ∀ r₁, DSupp {t | cK' (wv π s r₁).1 t = some q.2.1} (t₁ m₀ π false s ρ r₁).matrix :=
    fun r₁ ↦ (dsupp_t₁ m₀ π (dbFree_fixCall π s q) s hρ r₁).mono (by
      rintro t ⟨ht, h₁⟩
      change cK' (wv π s r₁).1 t = some q.2.1
      rw [fix_wv π ht h₁]
      exact ht.2.1)
  have hd₂ : ∀ r₁ r₂, DSupp {t | cH (cv π s r₁ r₂) t = some q.2.2}
      (t₂ m₀ π false s ρ r₁ r₂).matrix :=
    fun r₁ r₂ ↦ (dsupp_t₂ m₀ π (dbFree_fixCall π s q) s hρ r₁ r₂).mono (by
      rintro t ⟨⟨ht, h₁⟩, h₂⟩
      change cH (cv π s r₁ r₂) t = some q.2.2
      rw [(fix_answers π ht h₁ h₂).2.2.2]
      exact ht.2.2)
  have h₃ : ∀ r₁ r₂, ∑' r₃, diagMass {a | a.2 ∈ Bad} (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix =
      diagMass {a | a.2 ∈ Bad} (t₂ m₀ π false s ρ r₁ r₂).matrix :=
    fun r₁ r₂ ↦ sum_diag_qH m₀ _ q.2.2 _ hB (hd₂ r₁ r₂)
  have h₂ : ∀ r₁, ∑' r₂, diagMass {a | a.2 ∈ Bad} (t₂ m₀ π false s ρ r₁ r₂).matrix =
      diagMass {a | a.2 ∈ Bad} (t₁ m₀ π false s ρ r₁).matrix := fun r₁ ↦ by
    simp only [t₂_false]
    exact sum_diag_qK' m₀ _ q.2.1 hB (hd₁ r₁)
  have h₁ : ∑' r₁, diagMass {a | a.2 ∈ Bad} (t₁ m₀ π false s ρ r₁).matrix =
      diagMass {a | a.2 ∈ Bad} ρ.matrix := by
    simp only [t₁_false]
    exact sum_diag_qK m₀ s.1 q.1 hB (hρ.mono (by rintro t ⟨h, -⟩; exact h))
  simp only [h₃, h₂, h₁]

/-! ## The repeated call -/

/-- **On its page a call answers `outq π s q` on every branch.** -/
theorem trial_fixed (s : X × Z) (q : Ans) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) {ρ : SubState (A × St)}
    (hρ : DSupp (FixCall π s q) ρ.matrix) :
    trial m₀ π false s u F ρ =
      ∑' r₁, ∑' r₂, ∑' r₃, F (outq π s q) (t₃ m₀ π false s u ρ r₁ r₂ r₃) := by
  unfold trial
  refine tsum_congr fun r₁ ↦ tsum_congr fun r₂ ↦ tsum_congr fun r₃ ↦ ?_
  rcases t₃_cases m₀ π (G := Set.univ) (fun _ _ _ _ _ ↦ trivial) s q u
      (hρ.mono (by intro t ht; exact ⟨trivial, ht⟩)) r₁ r₂ r₃ with ⟨h₁, h₂, h₃⟩ | h0
  · rw [tout_eq π h₁ h₂ h₃]
  · rw [payoff_zero (hF _) _ h0, payoff_zero (hF _) _ h0]

/-- **A repeated call against a continuation paying `c` times a memory-blind mass.** -/
theorem trial_repeat_eq {G : Set St} (hG : DbFree G) (s : X × Z) (q : Ans)
    (u : X × Z → M → Option X → M) {Bad : Set St} (hB : MemBlind Bad)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) {c : ℝ≥0∞}
    (hc : ∀ σ : SubState (A × St), DSupp G σ.matrix →
      F (outq π s q) σ = c * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hρ : DSupp (G ∩ FixCall π s q) ρ.matrix) :
    trial m₀ π false s u F ρ = c * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  rw [trial_fixed m₀ π s q u hF (hρ.mono Set.inter_subset_right),
    ← trial_mass m₀ π s q u hB (hρ.mono Set.inter_subset_right)]
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_congr fun r₁ ↦ tsum_congr fun r₂ ↦ tsum_congr fun r₃ ↦
    hc _ (dsupp_t₃ m₀ π hG s u (hρ.mono Set.inter_subset_left) r₁ r₂ r₃)

/-- **A repeated call against a continuation bounded by `c` times a memory-blind mass.** -/
theorem trial_repeat_le {G : Set St} (hG : DbFree G) (s : X × Z) (q : Ans)
    (u : X × Z → M → Option X → M) {Bad : Set St} (hB : MemBlind Bad)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) {c : ℝ≥0∞}
    (hc : ∀ σ : SubState (A × St), DSupp G σ.matrix →
      F (outq π s q) σ ≤ c * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hρ : DSupp (G ∩ FixCall π s q) ρ.matrix) :
    trial m₀ π false s u F ρ ≤ c * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  rw [trial_fixed m₀ π s q u hF (hρ.mono Set.inter_subset_right),
    ← trial_mass m₀ π s q u hB (hρ.mono Set.inter_subset_right)]
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun r₁ ↦ tsum_le_tsum fun r₂ ↦ tsum_le_tsum fun r₃ ↦
    hc _ (dsupp_t₃ m₀ π hG s u (hρ.mono Set.inter_subset_left) r₁ r₂ r₃)

end leanSphincs.QuantumGame.Qrpm.Trial
