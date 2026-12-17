module

public import Proof.Qrpm.Assembly.TrialCut

@[expose] public section

/-!
# The stopped scan of digest calls

A first signing request scans a window of candidates `bs`, one digest call each, stopping at the
first answer that lands (`hit`). `scanV pr bs G` is the value of the scan against the
continuation `G` of the transcript (the visited candidates with their answers, in order),
actual (`pr = false`) or with the fresh projections of every call (`pr = true`).

* `scan_cut`: when the input `k` cells of all candidates are distinct, at capacity zero and fresh,
  and the grade leaves room for the reads, the projections cost at most
  `|bs| (2^-216.5 + 2^-217.5)` in amplitude, for every payoff continuation;
* `scan_law`: **the projected scan has the ideal stopped law** `ideal hit bs`: each answer an
  independent uniform digest, rejections continue, the first landing stops, an exhausted window
  ends in failure; against a continuation bounded by `g tr` times the mass of a read-stable
  diagonal event `Bad`, the projected scan is bounded by `ideal hit bs g` times the mass of `Bad`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-! ## Moving root errors through a projected call -/

theorem shift_layer {ι : Type} {ρ : SubState (A × St)} (τ : ι → SubState (A × St))
    (hτ : ∑' i, wt (τ i) ≤ wt ρ) (Φ Ψ : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ i, Φ i ^ (2⁻¹ : ℝ) ≤ Ψ i ^ (2⁻¹ : ℝ) + c * wt (τ i) ^ (2⁻¹ : ℝ)) :
    (∑' i, Φ i) ^ (2⁻¹ : ℝ) ≤ (∑' i, Ψ i) ^ (2⁻¹ : ℝ) + c * wt ρ ^ (2⁻¹ : ℝ) := by
  have k := Stopped.Costs.rpow_inv_two_tsum_le_mul_add (F := Φ) (τ := fun i ↦ wt (τ i)) (t := Ψ) c
    (fun i ↦ (h i).trans_eq (add_comm _ _))
  rw [add_comm] at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_right (Compare.root_mono hτ) _))

theorem tsum_wt_t₁ (pr : Bool) (s : X × Z) (ρ : SubState (A × St)) :
    ∑' r₁, wt (t₁ m₀ π pr s ρ r₁) ≤ wt ρ :=
  (tsum_le_tsum fun r₁ ↦ wt_keep _ (qK m₀ s.1 ρ r₁)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) ρ)

theorem tsum_wt_t₂ (pr : Bool) (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    ∑' r₂, wt (t₂ m₀ π pr s ρ r₁ r₂) ≤ wt (t₁ m₀ π pr s ρ r₁) :=
  (tsum_le_tsum fun r₂ ↦ wt_keep _ (qK' m₀ (wv π s r₁).1 (t₁ m₀ π pr s ρ r₁) r₂)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) _)

theorem tsum_wt_t₃ (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) :
    ∑' r₃, wt (t₃ m₀ π pr s u ρ r₁ r₂ r₃) ≤ wt (t₂ m₀ π pr s ρ r₁ r₂) := by
  simp only [t₃, wt_join]
  exact tsum_wt_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) _

/-- **Root errors of the continuation on the reached states pass through a call.** -/
theorem trial_shift (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F G : HashOutput → SubState (A × St) → ℝ≥0∞} (c : ℝ≥0∞) {ρ : SubState (A × St)}
    (h : ∀ r₁ r₂ r₃, F (tout π s r₁ r₂ r₃) (t₃ m₀ π pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      G (tout π s r₁ r₂ r₃) (t₃ m₀ π pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) +
        c * wt (t₃ m₀ π pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ)) :
    trial m₀ π pr s u F ρ ^ (2⁻¹ : ℝ) ≤ trial m₀ π pr s u G ρ ^ (2⁻¹ : ℝ) + c * wt ρ ^ (2⁻¹ : ℝ) :=
  shift_layer _ (tsum_wt_t₁ m₀ π pr s ρ) _ _ c fun r₁ ↦
    shift_layer _ (tsum_wt_t₂ m₀ π pr s ρ r₁) _ _ c fun r₂ ↦
      shift_layer _ (tsum_wt_t₃ m₀ π pr s u ρ r₁ r₂) _ _ c fun r₃ ↦ h r₁ r₂ r₃

theorem payoff_trial (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) :
    Payoff (trial m₀ π pr s u F) :=
  payoff_qpost m₀ (liftRead (.readK s.1 keepR))
    (G := fun r₁ τ ↦ afterK m₀ π pr s u F r₁ (join (retain
      {a | a.2 ∈ guard pr {t | Fresh true (wv π s r₁).1 t}} τ)))
    fun r₁ ↦ (payoff_afterK m₀ π pr s u hF r₁).restrict _

/-! ## Support of the reached states -/

theorem grade_join (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
    {t : ℕ} {τ : SubState ((Unit × A) × St)}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) τ.matrix) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) (join τ).matrix := by
  let _ := p.params
  have h' := h.imp (q' := Prod.snd)
    (S' := {s | GraphRuntime.Staged.Pruning.grade π mat y f s ∈ Set.Iic t}) fun _ h ↦ h
  exact (supp_join h').imp fun _ h ↦ h

theorem grade_t₃ (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
    (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} {t : ℕ}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) ρ.matrix) (r₁ r₂ r₃) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 3)) (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix := by
  let _ := p.params
  have h₁ := grade_keep π p mat y f (guard pr {t | Fresh true (wv π s r₁).1 t})
    (grade_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ h)
  have h₂ := grade_keep π p mat y f (guard pr {t | FreshH (cv π s r₁ r₂) t})
    (grade_qpost m₀ π p mat y f (liftRead (.readK' (wv π s r₁).1 keepR)) r₂ h₁)
  have h₃ := grade_join π p mat y f (grade_qpost m₀ π p mat y f
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃ h₂)
  exact h₃

/-- Fresh `k` cells other than the input cell. -/
def FreshAll (L : List X) : Set St := {t | ∀ x ∈ L, Fresh false x t}

theorem freshAll_t₃ (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {L : List X}
    (hL : s.1 ∉ L) {ρ : SubState (A × St)}
    (h : QuerySupportedOn Prod.snd (FreshAll L) ρ.matrix) (r₁ r₂ r₃) :
    QuerySupportedOn Prod.snd (FreshAll (S := S) (M := M) L) (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix := by
  have h₁ := supp_keep (guard pr {t | Fresh true (wv π s r₁).1 t})
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK s.1 keepR)) r₁
      (fun t t' hk ht x hx ↦ fresh_readK (x := s.1) (fun e ↦ hL (e ▸ hx)) hk
        ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h)
  have h₂ := supp_keep (guard pr {t | FreshH (cv π s r₁ r₂) t})
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
      (fun t t' hk ht x hx ↦ fresh_readK' hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₁)
  exact supp_join (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L)
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃
    (fun t t' hk ht x hx ↦ fresh_readH hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₂)

/-! ## The scan -/

/-- The permutation input of a call. -/
noncomputable def inState (x : GraphSigner.Input) : X × Z := keccakStateEquiv (absorbOne x.val)

theorem inState_snd (x : GraphSigner.Input) : (inState x).2 = 0 := by
  have hl : x.val.length < 136 := by
    rcases x.2 with h | h <;> rw [h] <;> decide
  rw [inState, absorbOne_eq hl, Equiv.apply_symm_apply]
  rfl

variable (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

/-- **The stopped scan** of the candidates `bs` against the continuation `G` of its transcript. -/
noncomputable def scanV (pr : Bool) :
    List Base → (List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) → SubState (A × St) → ℝ≥0∞
  | [], G, ρ => G [] ρ
  | b :: bs, G, ρ => trial m₀ π pr (inState (inp b)) (u (inp b))
      (fun y σ ↦ if hit y then G [(b, y)] σ else scanV pr bs (fun tr ↦ G ((b, y) :: tr)) σ) ρ

theorem payoff_scanV (pr : Bool) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr)) :
    Payoff (scanV m₀ π inp u hit pr bs G) := by
  induction bs generalizing G with
  | nil => exact hG []
  | cons b bs ih =>
    show Payoff (fun ρ ↦ scanV m₀ π inp u hit pr (b :: bs) G ρ)
    simp only [scanV]
    refine payoff_trial m₀ π pr _ _ fun y ↦ ?_
    by_cases h : hit y
    · simp only [h, ↓reduceIte]
      exact hG _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih fun tr ↦ hG _

/-- The input `k` cells of the candidates. -/
noncomputable def cells (bs : List Base) : List X := bs.map fun b ↦ (inState (inp b)).1

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- **The fresh projections of the whole scan cost at most `|bs| (2^-216.5 + 2^-217.5)` in
amplitude**, for every payoff continuation of the transcript. -/
theorem scan_cut (ht : Thin π) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr))
    {ρ : SubState (A × St)} (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T + 3 * bs.length ≤ 2^72) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤ scanV m₀ π inp u hit true bs G ρ ^ (2⁻¹ : ℝ) +
      bs.length * (((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)) *
        wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  induction bs generalizing G ρ T with
  | nil =>
    show G [] ρ ^ (2⁻¹ : ℝ) ≤ G [] ρ ^ (2⁻¹ : ℝ) + _
    rw [List.length_nil, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  | cons b bs ih =>
    set a := ((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : (inState (inp b)).1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false (inState (inp b)).1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    have hlen : T + 3 + 3 * bs.length ≤ 2^72 := by
      simp only [List.length_cons] at hT
      linarith
    have hF (pr : Bool) : ∀ y, Payoff (fun σ ↦ if hit y then G [(b, y)] σ else
        scanV m₀ π inp u hit pr bs (fun tr ↦ G ((b, y) :: tr)) σ) := fun y ↦ by
      by_cases h : hit y
      · simp only [h, ↓reduceIte]
        exact hG _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact payoff_scanV m₀ π inp u hit pr bs fun tr ↦ hG _
    have c₁ := trial_cut m₀ π p mat y f ht (inState (inp b)) (inState_snd _) (u (inp b)) (hF false)
      hρb hg (by linarith)
    have c₂ := trial_shift m₀ π true (inState (inp b)) (u (inp b)) (F := fun y σ ↦
        if hit y then G [(b, y)] σ else scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, y) :: tr)) σ)
      (G := fun y σ ↦
        if hit y then G [(b, y)] σ else scanV m₀ π inp u hit true bs (fun tr ↦ G ((b, y) :: tr)) σ)
      (bs.length * a) (ρ := ρ) fun r₁ r₂ r₃ ↦ by
        by_cases h : hit (tout π (inState (inp b)) r₁ r₂ r₃)
        · simp only [h, ↓reduceIte]
          exact le_self_add
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact ih (G := fun tr ↦ G ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
            (fun tr ↦ hG _) hnd'
            (freshAll_t₃ m₀ π true _ _ hb hρs r₁ r₂ r₃)
            (grade_t₃ m₀ π p mat y f true _ _ hg r₁ r₂ r₃) hlen
    change scanV m₀ π inp u hit false (b :: bs) G ρ ^ (2⁻¹ : ℝ) ≤
      scanV m₀ π inp u hit true (b :: bs) G ρ ^ (2⁻¹ : ℝ) + _
    simp only [scanV]
    refine c₁.trans ((add_le_add c₂ le_rfl).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [a]
    ring

/-! ## The ideal stopped law -/

/-- **The ideal stopped scan**: independent uniform digests, a rejection continues with the next
candidate, the first landing stops, exhaustion leaves the transcript of all rejections. -/
noncomputable def ideal :
    List Base → (List (Base × HashOutput) → ℝ≥0∞) → ℝ≥0∞
  | [], g => g []
  | b :: bs, g => avg fun y : HashOutput ↦
      if hit y then g [(b, y)] else ideal bs fun tr ↦ g ((b, y) :: tr)

/-- **The projected scan has the ideal stopped law**, including rejection and failure, jointly
with every read-stable diagonal event. -/
theorem scan_law {Bad : Set St} (hB : ReadStable (S := S) (M := M) Bad) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    {g : List (Base × HashOutput) → ℝ≥0∞}
    (hG : ∀ tr σ, G tr σ ≤ g tr * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix) :
    scanV m₀ π inp u hit true bs G ρ ≤ ideal hit bs g * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  induction bs generalizing G g ρ with
  | nil => exact hG [] ρ
  | cons b bs ih =>
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : (inState (inp b)).1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false (inState (inp b)).1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    refine trial_law m₀ π hB (inState (inp b)) (u (inp b))
      (f := fun y ↦ if hit y then g [(b, y)] else ideal hit bs fun tr ↦ g ((b, y) :: tr))
      (fun r₁ r₂ r₃ ↦ ?_) hρb
    by_cases h : hit (tout π (inState (inp b)) r₁ r₂ r₃)
    · simp only [h, ↓reduceIte]
      exact hG _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih (G := fun tr ↦ G ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
        (g := fun tr ↦ g ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
        (fun tr σ ↦ hG _ σ) hnd' (freshAll_t₃ m₀ π true _ _ hb hρs r₁ r₂ r₃)

end leanSphincs.QuantumGame.Qrpm.Trial
