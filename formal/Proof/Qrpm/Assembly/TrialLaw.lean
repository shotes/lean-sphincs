module

public import Proof.Qrpm.Assembly.TrialAsk

@[expose] public section

/-!
# The law of the projected digest call

On a state whose input `k` cell is fresh, the projected call (`trial true`) reads three fresh cells
in a row: `k` at the input rate, `k'` at the actual intermediate rate and `h` at the actual
capacity. Each read is an exact uniform draw whose outcome carries exactly its share of the mass of
every diagonal event `Bad` that the reads do not move (`diag_qpost`). The answer
`readState (w.1 + h, c)` is therefore a uniform digest independent of `Bad`:

* `trial_law`: against a continuation bounded by `f y` times the mass of `Bad`, the projected call
  is bounded by `avg f` times the mass of `Bad` before the call;
* `trial_shift`: root errors of the continuation on the reachable states pass through the call.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped
open scoped Kronecker ENNReal

/-! ## Uniform digests of a uniform rate -/

theorem card_out256_fiber (d : BitVec 256) : (Finset.univ.filter fun x : X ↦ out256 x = d).card = 2 ^ 832 := by
  have h : (Finset.univ.filter fun x : X ↦ out256 x = d) =
      Finset.univ.filter fun x : X ↦ keccakOut x = bitsEquiv 256 d := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, out256, Equiv.symm_apply_eq]
    rfl
  rw [h]
  exact card_keccakOut_fiber _

/-- **A uniform rate translated by `a` has a uniform digest**, whatever the capacity. -/
theorem sum_out (f : BitVec 256 → ℝ≥0∞) (a : X) (c : Z) :
    ∑ h : X, (Fintype.card X : ℝ≥0∞)⁻¹ * f (readState (keccakStateEquiv.symm (a + h, c))) =
      avg f := by
  have e1 (h : X) : readState (keccakStateEquiv.symm (a + h, c)) = out256 (a + h) := by
    simp [readState]
  simp only [e1]
  rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.addLeft a) (fun h ↦ f (out256 (a + h)))
    (fun h ↦ f (out256 h)) (fun _ ↦ rfl), ← Finset.sum_fiberwise Finset.univ out256 fun h ↦ f (out256 h)]
  have e2 (y : BitVec 256) : ∑ h ∈ Finset.univ.filter (fun h : X ↦ out256 h = y), f (out256 h) =
      2 ^ 832 * f y := by
    have e3 : ∑ h ∈ Finset.univ.filter (fun h : X ↦ out256 h = y), f (out256 h) =
        ∑ h ∈ Finset.univ.filter (fun h : X ↦ out256 h = y), f y := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      split_ifs with he
      · rw [he]
      · rfl
    rw [e3, Finset.sum_const, card_out256_fiber, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [e2]
  rw [← Finset.mul_sum, ← mul_assoc, avg]
  congr 1
  rw [show Fintype.card X = 2 ^ 1088 from card_keccakRate, Fintype.card_bitVec, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm, show 1088 = 832 + 256 by rfl]
  exact Load.two_pow_mul_inv 832 256

/-! ## Sums over read outcomes -/

theorem tsum_option_prod {V W : Type} [Fintype V] [Fintype W] (g : Option V × W → ℝ≥0∞) :
    ∑' r, g r = ∑ w, g (none, w) + ∑ v, ∑ w, g (some v, w) := by
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option]

theorem sum_inv_card {V : Type} [Fintype V] [Nonempty V] (c : ℝ≥0∞) :
    ∑ _v : V, (Fintype.card V : ℝ≥0∞)⁻¹ * c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))


/-- Diagonal events not moved by any read port. -/
def ReadStable (Bad : Set (Live.State X Z S M)) : Prop :=
  ∀ (c : HwRead X Z (Finset S × M)) (r : c.Result) (t s : Live.State X Z S M),
    hwReadKraus c r ((), t) ((), s) ≠ 0 → (t ∈ Bad ↔ s ∈ Bad)

theorem readStable_univ : ReadStable (S := S) (M := M) Set.univ :=
  fun _ _ _ _ _ ↦ Iff.rfl

variable {Bad : Set (Live.State X Z S M)}

theorem stable_readK (hB : ReadStable (S := S) (M := M) Bad) (x : X)
    (u : (Finset S × M) → Option Z → Finset S × M) (z : Z) (m : Finset S × M) (t s : Live.State X Z S M)
    (h : readKrausK x u (some z, m) t s ≠ 0) : t ∈ Bad ↔ s ∈ Bad :=
  hB (.readK x u) (some z, m) t s (by
    rw [hwReadKraus, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    exact h)

theorem stable_readK' (hB : ReadStable (S := S) (M := M) Bad) (x : X)
    (u : (Finset S × M) → Option Z → Finset S × M) (z : Z) (m : Finset S × M) (t s : Live.State X Z S M)
    (h : readKrausK' x u (some z, m) t s ≠ 0) : t ∈ Bad ↔ s ∈ Bad :=
  hB (.readK' x u) (some z, m) t s (by
    rw [hwReadKraus, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    exact h)

theorem stable_readH (hB : ReadStable (S := S) (M := M) Bad) (c : Z)
    (u : (Finset S × M) → Option X → Finset S × M) (h₀ : X) (m : Finset S × M) (t s : Live.State X Z S M)
    (h : readKrausH c u (some h₀, m) t s ≠ 0) : t ∈ Bad ↔ s ∈ Bad :=
  hB (.readH c u) (some h₀, m) t s (by
    rw [hwReadKraus, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    exact h)

/-- The rest of a read: the mass of `Bad` over all outcomes at a fresh cell, for any outcome
value type with an exact Gram operator, is the mass of `Bad` before the read. -/
theorem sum_diag_fresh (c : HwRead X Z (Finset S × M)) {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (res : V → (Finset S × M) → c.Result)
    (K : V → (Finset S × M) → Matrix (Live.State X Z S M) (Live.State X Z S M) ℂ)
    (hstep : ∀ v m, hwReadKraus c (res v m) = (1 : Matrix Unit Unit ℂ) ⊗ₖ K v m) (f : Set (Live.State X Z S M))
    (hG : ∀ v m, (K v m * setProj f)ᴴ * (K v m * setProj f) =
      (Fintype.card V : ℂ)⁻¹ • setProj {s | s ∈ f ∧ s.2.2 = m})
    (hb : ∀ v m t s, K v m t s ≠ 0 → (t ∈ Bad ↔ s ∈ Bad))
    {σ : SubState (A × Live.State X Z S M)} (hσ : QuerySupportedOn Prod.snd f σ.matrix) (v : V) :
    ∑ m, diagMass {a | a.2 ∈ Bad} (qpost m₀ c σ (res v m)).matrix =
      (Fintype.card V : ℝ≥0∞)⁻¹ * diagMass {a | a.2 ∈ Bad} σ.matrix := by
  simp only [diag_qpost m₀ c res K hstep f hG Bad hb hσ v]
  rw [← Finset.mul_sum]
  congr 1
  have he (m : Finset S × M) : {a : A × Live.State X Z S M | a.2 ∈ f ∧ a.2.2.2 = m ∧ a.2 ∈ Bad} =
      {a | a ∈ ({a | a.2 ∈ Bad} ∩ {a | a.2 ∈ f}) ∧ a.2.2.2 = m} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  simp only [he]
  rw [sum_diag_mem, diag_inter_of_supp Prod.snd f _ hσ]

/-! ## The three fresh reads -/

local notation "St" => Live.State X Z S M

theorem diag_keep (G : Set St) (τ : SubState ((Unit × A) × St)) :
    diagMass {a | a.2 ∈ Bad} (keep G τ).matrix ≤ diagMass {a | a.2 ∈ Bad} τ.matrix := by
  rw [keep, diag_join_snd, diag_retain]
  exact diagMass_mono Set.inter_subset_left _

/-- A fresh `k` read keeps the mass of `Bad` over all its outcomes. -/
theorem tsum_diag_qK (hB : ReadStable (S := S) (M := M) Bad) (x : X)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd {t | Fresh false x t} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ Bad} (qK m₀ x σ r).matrix = diagMass {a | a.2 ∈ Bad} σ.matrix := by
  have h0 (w : Finset S × M) : diagMass {a | a.2 ∈ Bad} (qK m₀ x σ (none, w)).matrix = 0 := by
    rw [show (qK m₀ x σ (none, w)).matrix = 0 from none_readK m₀ w hσ, diagMass_zero]
  have h1 (z : Z) : ∑ w, diagMass {a | a.2 ∈ Bad} (qK m₀ x σ (some z, w)).matrix =
      (Fintype.card Z : ℝ≥0∞)⁻¹ * diagMass {a | a.2 ∈ Bad} σ.matrix :=
    sum_diag_fresh m₀ (liftRead (.readK x keepR)) (fun z m ↦ (some z, m))
      (fun z m ↦ Live.step false x (fun m o ↦ (m.1, keepR m.2 o)) (some z, m)) (fun _ _ ↦ rfl) {t | Fresh false x t}
      (fun z m ↦ gram false x _ z m) (fun z m t s h ↦ stable_readK hB x (fun m o ↦ (m.1, keepR m.2 o)) z m t s h) hσ z
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add,
    Finset.sum_congr rfl fun z _ ↦ h1 z]
  exact sum_inv_card _

/-- A fresh `k'` read keeps the mass of `Bad` over all its outcomes. -/
theorem tsum_diag_qK' (hB : ReadStable (S := S) (M := M) Bad) (x : X)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd {t | Fresh true x t} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ Bad} (qK' m₀ x σ r).matrix = diagMass {a | a.2 ∈ Bad} σ.matrix := by
  have h0 (w : Finset S × M) : diagMass {a | a.2 ∈ Bad} (qK' m₀ x σ (none, w)).matrix = 0 := by
    rw [show (qK' m₀ x σ (none, w)).matrix = 0 from none_readK' m₀ w hσ, diagMass_zero]
  have h1 (z : Z) : ∑ w, diagMass {a | a.2 ∈ Bad} (qK' m₀ x σ (some z, w)).matrix =
      (Fintype.card Z : ℝ≥0∞)⁻¹ * diagMass {a | a.2 ∈ Bad} σ.matrix :=
    sum_diag_fresh m₀ (liftRead (.readK' x keepR)) (fun z m ↦ (some z, m))
      (fun z m ↦ Live.step true x (fun m o ↦ (m.1, keepR m.2 o)) (some z, m)) (fun _ _ ↦ rfl) {t | Fresh true x t}
      (fun z m ↦ gram true x _ z m) (fun z m t s h ↦ stable_readK' hB x (fun m o ↦ (m.1, keepR m.2 o)) z m t s h) hσ z
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add,
    Finset.sum_congr rfl fun z _ ↦ h1 z]
  exact sum_inv_card _

/-- **The answer at a fresh `h` cell is uniform and independent of `Bad`.** -/
theorem tsum_diag_qH (hB : ReadStable (S := S) (M := M) Bad) (a : X) (c : Z)
    (u : M → Option X → M) (f : BitVec 256 → ℝ≥0∞)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd {t | FreshH c t} σ.matrix) :
    ∑' r, f (readState (keccakStateEquiv.symm (a + r.1.getD 0, c))) *
      diagMass {a | a.2 ∈ Bad} (qH m₀ c u σ r).matrix =
        avg f * diagMass {a | a.2 ∈ Bad} σ.matrix := by
  have h0 (w : Finset S × M) : f (readState (keccakStateEquiv.symm (a + (none : Option X).getD 0, c))) *
      diagMass {a | a.2 ∈ Bad} (qH m₀ c u σ (none, w)).matrix = 0 := by
    rw [show (qH m₀ c u σ (none, w)).matrix = 0 from none_readH m₀ w hσ, diagMass_zero, mul_zero]
  have hs (h₀ : X) : ∑ w, diagMass {a | a.2 ∈ Bad} (qH m₀ c u σ (some h₀, w)).matrix =
      (Fintype.card X : ℝ≥0∞)⁻¹ * diagMass {a | a.2 ∈ Bad} σ.matrix :=
    sum_diag_fresh m₀ (liftRead (.readH c u)) (fun h₀ m ↦ (some h₀, m))
      (fun h₀ m ↦ readKrausH c _ (some h₀, m)) (fun _ _ ↦ rfl) {t | FreshH c t}
      (fun h₀ m ↦ by
        rw [← freshProj_eq, ← freshMemProj_eq]
        exact Stopped.gram_readKrausH_fresh c _ h₀ m)
      (fun h₀ m t s h ↦ stable_readH hB c _ h₀ m t s h) hσ h₀
  have h1 (h₀ : X) : ∑ w, f (readState (keccakStateEquiv.symm (a + (some h₀).getD 0, c))) *
      diagMass {a | a.2 ∈ Bad} (qH m₀ c u σ (some h₀, w)).matrix =
      (Fintype.card X : ℝ≥0∞)⁻¹ * f (readState (keccakStateEquiv.symm (a + h₀, c))) *
        diagMass {a | a.2 ∈ Bad} σ.matrix := by
    rw [← Finset.mul_sum, hs, Option.getD_some]
    ring
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add,
    Finset.sum_congr rfl fun h₀ _ ↦ h1 h₀, ← Finset.sum_mul, sum_out]

/-! ## The law of the projected call -/

theorem supp_t₁ (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} (t₁ m₀ π true s ρ r₁).matrix :=
  supp_join (supp_retain_self Prod.snd _ _)

theorem supp_t₂ (s : X × Z) (ρ : SubState (A × St)) (r₁ r₂ : Option Z × (Finset S × M)) :
    QuerySupportedOn Prod.snd {t | FreshH (cv π s r₁ r₂) t} (t₂ m₀ π true s ρ r₁ r₂).matrix :=
  supp_join (supp_retain_self Prod.snd _ _)

/-- **The projected digest call has the ideal law.** Against a continuation bounded, on the
states the call reaches, by `f y` times the mass of a read-stable diagonal event `Bad`, the
projected call from a state whose input `k` cell is fresh is bounded by the average of `f` over
uniform digests times the mass of `Bad`.
In particular (`Bad = univ`) every digest has probability at most `2^-256`, and the conditional
mass of `Bad` is not raised by the answer. -/
theorem trial_law (hB : ReadStable (S := S) (M := M) Bad) (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} {f : HashOutput → ℝ≥0∞}
    {ρ : SubState (A × St)}
    (hF : ∀ r₁ r₂ r₃, F (tout π s r₁ r₂ r₃) (t₃ m₀ π true s u ρ r₁ r₂ r₃) ≤
      f (tout π s r₁ r₂ r₃) * diagMass {a | a.2 ∈ Bad} (t₃ m₀ π true s u ρ r₁ r₂ r₃).matrix)
    (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix) :
    trial m₀ π true s u F ρ ≤ avg f * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  unfold trial
  have hH (r₁ r₂ : Option Z × (Finset S × M)) :
      ∑' r₃, F (tout π s r₁ r₂ r₃) (t₃ m₀ π true s u ρ r₁ r₂ r₃) ≤
        avg f * diagMass {a | a.2 ∈ Bad} (t₂ m₀ π true s ρ r₁ r₂).matrix := by
    refine (tsum_le_tsum fun r₃ ↦ hF r₁ r₂ r₃).trans (le_of_eq ?_)
    simp only [t₃, diag_join_snd]
    exact tsum_diag_qH m₀ hB _ _ _ (fun y ↦ f y) (supp_t₂ m₀ π s ρ r₁ r₂)
  have hK' (r₁ : Option Z × (Finset S × M)) :
      ∑' r₂, diagMass {a | a.2 ∈ Bad} (t₂ m₀ π true s ρ r₁ r₂).matrix ≤
        diagMass {a | a.2 ∈ Bad} (t₁ m₀ π true s ρ r₁).matrix :=
    (tsum_le_tsum fun r₂ ↦ diag_keep _ _).trans
      (tsum_diag_qK' m₀ hB _ (supp_t₁ m₀ π s ρ r₁)).le
  have hK : ∑' r₁, diagMass {a | a.2 ∈ Bad} (t₁ m₀ π true s ρ r₁).matrix ≤
      diagMass {a | a.2 ∈ Bad} ρ.matrix :=
    (tsum_le_tsum fun r₁ ↦ diag_keep _ _).trans (tsum_diag_qK m₀ hB _ hρ).le
  calc _ ≤ ∑' r₁, ∑' r₂, avg f * diagMass {a | a.2 ∈ Bad} (t₂ m₀ π true s ρ r₁ r₂).matrix :=
        tsum_le_tsum fun r₁ ↦ tsum_le_tsum fun r₂ ↦ hH r₁ r₂
    _ ≤ ∑' r₁, avg f * diagMass {a | a.2 ∈ Bad} (t₁ m₀ π true s ρ r₁).matrix := by
        refine tsum_le_tsum fun r₁ ↦ ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hK' r₁) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hK _

end leanSphincs.QuantumGame.Qrpm.Trial
