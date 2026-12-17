module

public import Proof.Qrpm.Assembly.JudgeCreditLeaf
public import Proof.Qrpm.Assembly.JudgeShadowBound
public import Proof.Quantum.StaticWave.Reserve
public import Proof.Quantum.StaticWave.Exposure

@[expose] public section

/-!
# The judge's winning leaves off terminal contact, against the shadow event

For an arbitrary set `C` of final registers and an arbitrary terminal event `B` with upward closed
slices and the fresh bound `ε` below `N + 1` entries, if every register of the invariant whose view
holds an accepting log is in `B ∪ C`, the winning leaves of the judge projected off `C` weigh at most
`reserve (mass B ρ) (6 ε · wt ρ) (wt ρ) 2¹² 2⁻⁴²` from grade at most `t`, `t + 3 · 920 ≤ N`
(`judge_credit`). The shadow event at grade `2⁷²` is the instance `judge_credit_shadow`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
  _root_.Quantum.QuantumRuntime Qrom.Assembly.JudgeLeaf
open scoped Classical ENNReal Kronecker ComplexOrder

/-! ## Square-root closure -/

section close

/-- The square root on `ℝ≥0∞` as the power `2⁻¹`. -/
noncomputable abbrev rtC (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (2⁻¹ : ℝ)

theorem rtC_sq (y : ℝ≥0∞) : rtC (y ^ 2) = y := by
  unfold rtC
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem rtC_add (x y : ℝ≥0∞) : rtC (x + y) ≤ rtC x + rtC y :=
  ENNReal.rpow_add_le_add_rpow x y (by norm_num) (by norm_num)

theorem rtC_mul (x y : ℝ≥0∞) : rtC (x * y) = rtC x * rtC y :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem rtC_mono {x y : ℝ≥0∞} (h : x ≤ y) : rtC x ≤ rtC y :=
  ENNReal.rpow_le_rpow h (by norm_num)

/-- **Closing the square root** of `(n √(ε τ) + √(pot + n (ε + a) τ))² + c τ`. -/
theorem closeG (n : ℕ) {Pw pot ε a c τ k e₀ : ℝ≥0∞} (e : ℝ≥0∞) (he : 2 * e = e₀)
    (hn : (n : ℝ≥0∞) + rtC n ≤ k) (ha : n * a ≤ e ^ 2) (hc : c ≤ e ^ 2)
    (hP : Pw ≤ ((n : ℝ≥0∞) * rtC (ε * τ) + rtC (pot + (n : ℝ≥0∞) * (ε + a) * τ)) ^ 2 + c * τ) :
    rtC Pw ≤ rtC pot + k * rtC (6 * ε * τ) + e₀ * rtC τ := by
  have h1 : rtC Pw ≤ (n : ℝ≥0∞) * rtC (ε * τ) + rtC (pot + (n : ℝ≥0∞) * (ε + a) * τ) +
      rtC (c * τ) :=
    (rtC_mono hP).trans ((rtC_add _ _).trans (by rw [rtC_sq]))
  have hsplit : pot + (n : ℝ≥0∞) * (ε + a) * τ = pot + n * (ε * τ) + (n * a) * τ := by ring
  have h2 : rtC (pot + (n : ℝ≥0∞) * (ε + a) * τ) ≤
      rtC pot + rtC n * rtC (ε * τ) + rtC ((n * a) * τ) := by
    rw [hsplit, ← rtC_mul]
    refine (rtC_add _ _).trans ?_
    gcongr
    exact rtC_add _ _
  have h6 : (1 : ℝ≥0∞) ≤ rtC 6 := by
    rw [← ENNReal.one_rpow (2⁻¹ : ℝ)]
    exact rtC_mono (by norm_num)
  have he2 : ∀ x, rtC (e ^ 2 * x) = e * rtC x := fun x ↦ by rw [rtC_mul, rtC_sq]
  have hA : rtC ((n * a) * τ) ≤ e * rtC τ := (rtC_mono (by gcongr)).trans_eq (he2 τ)
  have hC : rtC (c * τ) ≤ e * rtC τ := (rtC_mono (by gcongr)).trans_eq (he2 τ)
  have hmain : (n : ℝ≥0∞) * rtC (ε * τ) + rtC n * rtC (ε * τ) ≤ k * rtC (6 * ε * τ) := by
    rw [mul_assoc 6, rtC_mul 6, ← add_mul, ← mul_assoc]
    gcongr
    calc (n : ℝ≥0∞) + rtC n ≤ k * 1 := by rw [mul_one]; exact hn
      _ ≤ k * rtC 6 := by gcongr
  calc rtC Pw ≤ (n : ℝ≥0∞) * rtC (ε * τ) + (rtC pot + rtC n * rtC (ε * τ) + e * rtC τ) +
        e * rtC τ := h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = rtC pot + ((n : ℝ≥0∞) * rtC (ε * τ) + rtC n * rtC (ε * τ)) + (2 * e) * rtC τ := by ring
    _ ≤ rtC pot + k * rtC (6 * ε * τ) + e₀ * rtC τ := by
        rw [he]
        gcongr

theorem two_mul_half42 : 2 * ((2 ^ 42 : ℝ≥0∞)⁻¹ / 2) = (2 ^ 42 : ℝ≥0∞)⁻¹ :=
  ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem calls_le : (((3 * 920 : ℕ)) : ℝ≥0∞) + rtC ((3 * 920 : ℕ) : ℝ≥0∞) ≤ 2 ^ 12 := by
  have h53 : rtC (2760 : ℝ≥0∞) ≤ 53 := by
    rw [← rtC_sq 53]
    exact rtC_mono (by norm_num)
  calc (((3 * 920 : ℕ)) : ℝ≥0∞) + rtC ((3 * 920 : ℕ) : ℝ≥0∞) ≤ 2760 + 53 := by
        push_cast
        exact add_le_add (by norm_num) h53
    _ ≤ 2 ^ 12 := by norm_num

theorem keccak_small_a : (((3 * 920 : ℕ)) : ℝ≥0∞) * (2 / (Fintype.card KeccakRate : ℝ≥0∞) +
    2 / (Fintype.card KeccakCapacity : ℝ≥0∞)) ≤ ((2 ^ 42 : ℝ≥0∞)⁻¹ / 2) ^ 2 := by
  rw [card_keccakRate, card_keccakCapacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (2 : ℝ≥0∞) / 2 ^ 1088 ≤ 2 / 2 ^ 256 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 2
  have h2 : (2 : ℝ≥0∞) / 2 ^ 512 ≤ 2 / 2 ^ 256 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 2
  refine le_trans (by gcongr) (?_ : (((3 * 920 : ℕ)) : ℝ≥0∞) * (2 / 2 ^ 256 + 2 / 2 ^ 256) ≤ _)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  norm_num

theorem keccak_small_c : ENNReal.ofReal (readError KeccakRate KeccakCapacity 920 920 920) ≤
    ((2 ^ 42 : ℝ≥0∞)⁻¹ / 2) ^ 2 := by
  rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness)]
  simp only [readError, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  rw [card_keccakRate, card_keccakCapacity]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (920 : ℝ) / 2 ^ 1088 ≤ 920 / 2 ^ 256 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2 : ((920 : ℝ) + 920) / 2 ^ 512 ≤ (920 + 920) / 2 ^ 256 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  calc 2 * ((920 : ℝ) / 2 ^ 1088 + (920 + 920) / 2 ^ 512)
      ≤ 2 * ((920 : ℝ) / 2 ^ 256 + (920 + 920) / 2 ^ 256) := by gcongr
    _ ≤ ((2 ^ 42)⁻¹ / 2) ^ 2 := by norm_num

end close

/-! ## Runtime 2 with record ports -/

section record

variable {S M' : Type} {iS : Fintype S} {dS : DecidableEq S} {iM : Fintype M'}
  {dM : DecidableEq M'} {par : Params}

/-- **Held reads off `C` against an event `B`** with upward closed slices and the fresh bound `ε`
below `N + 1` entries, on runtime 2 with record ports. -/
theorem runtimeR_credit (B C : Set (HwReg X Z (Finset S × M')))
    (hup : ∀ W m, UpClosed (slice B W m)) {N t n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (Inv : Hw X Z × (Finset S × M') → Prop) (I : HwReg X Z (Finset S × M') → Prop) {α : Type}
    {W : Set α} (m₀ : Finset S × M') {A Bq : QReg} (x : QComp (recHwSpec X Z S M') A Bq α)
    (hx : Held (LeafGoodD (B ∪ C) Inv I W 920 920 920) x [])
    (hcalls : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hkeep : IFreeM.IsChargeBound x (portCharge (nonKeep X Z (Finset S × M') (recSpec S M'))) 0)
    (htn : t + n ≤ N) (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z (Finset S × M')) ρ.matrix))
    (hg : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    ∑' r, Cut.wt (Cut.retain {x | x.2 ∉ C} (((runtimeR m₀).run₂ .instruments x).post ρ r)) *
        W.indicator 1 r ≤
      ((n : ℝ≥0∞) * rtC (ε * ENNReal.ofReal ρ.matrix.trace.re) +
        rtC (QuantumRuntime.potential (hwProjector B) ρ.matrix +
          n * keepCost X Z ε * ENNReal.ofReal ρ.matrix.trace.re)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  have h1 := JudgeCredit.tsum_retain_le (hwEmpty X Z) m₀ recStep B C Inv I W 920 920 920 x hx ρ hs
  have h2 := rpow_inv_two_eventWeight_keepReads_le B hup (hwEmpty KeccakRate KeccakCapacity) m₀
    (T := recSpec S M') recStep stepsKeepNoBot_recStep
    (fun T r n σ hσ ↦ querySupportedOn_recStep T r n σ hσ) hεtop hε .instruments x hcalls hkeep
    htn ρ.posSemidef hg (hs.mono fun s h ↦ h.1)
  rw [tsum_rpow_inv_two_ite] at h2
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h3
  exact h1.trans (add_le_add h3 le_rfl)

/-- **Held reads off `C` against the shadow event on runtime 2 with record ports.** -/
theorem runtimeR_credit_shadow (π : Equiv.Perm (X × Z)) (hπ : PermGood π 18) {Nh N t n : ℕ}
    {F : Hw X Z}
    {structTgt : Hw X Z → Finset S × M' → List X → Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset S × M' → List X → Bool} {d : Multiset ForsPrice.View}
    (C : Set (HwReg X Z (Finset S × M'))) (Inv : Hw X Z × (Finset S × M') → Prop)
    (I : HwReg X Z (Finset S × M') → Prop) {α : Type} {W : Set α} (m₀ : Finset S × M')
    {A Bq : QReg} (x : QComp (recHwSpec X Z S M') A Bq α)
    (hx : Held (LeafGoodD (Shadow.shadowBad π Nh F structTgt covTail d ∪ C) Inv I W 920 920 920)
      x [])
    (hcalls : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hkeep : IFreeM.IsChargeBound x (portCharge (nonKeep X Z (Finset S × M') (recSpec S M'))) 0)
    (htn : t + n ≤ N) (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z (Finset S × M')) ρ.matrix))
    (hg : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    ∑' r, Cut.wt (Cut.retain {x | x.2 ∉ C} (((runtimeR m₀).run₂ .instruments x).post ρ r)) *
        W.indicator 1 r ≤
      ((n : ℝ≥0∞) * rtC (Event.qrpmRate (Nh + (N + 1)) d * ENNReal.ofReal ρ.matrix.trace.re) +
        rtC (QuantumRuntime.potential (hwProjector (Shadow.shadowBad π Nh F structTgt covTail d))
            ρ.matrix + n * keepCost X Z (Event.qrpmRate (Nh + (N + 1)) d) *
              ENNReal.ofReal ρ.matrix.trace.re)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re :=
  runtimeR_credit _ C (fun W m ↦ Shadow.upClosed_slice_shadowBad W m)
    (Event.qrpmRate_ne_top _ d) (fun W m ↦ Shadow.freshBound_slice_shadowBad hπ (N + 1) W m) Inv I
    m₀ x hx hcalls hkeep htn ρ hs hg

end record

variable {M : Type} [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)
  (f : JointKey) (m₀ : M) (o : Output)

/-- **The judge's winning leaves off terminal contact `C`, against an event `B`** with upward
closed slices and the fresh bound `ε` below `N + 1` entries, from grade at most `t`,
`t + 3 · 920 ≤ N`. -/
theorem judge_credit (B C : Set (Store p M)) (hup : ∀ W m, UpClosed (slice B W m)) {N t : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (htN : t + 3 * 920 ≤ N) (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (I : Store p M → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (B ∪ C) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    letI := p.params
    (∑' r, Cut.wt (Cut.retain {x | x.2 ∉ C} (((oracle p m₀).run₂ .instruments
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o)).post ρ r)) *
          Won.indicator 1 r) ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass B ρ) (6 * ε * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 42)⁻¹) := by
  let := p.params
  have h := runtimeR_credit B C hup hεtop hε Inv I (W := Won) (∅, m₀) _ hx
    (judge_calls (M := M) π p P T y f o) (judge_nonKeep (M := M) π p P T y f o) htN ρ hs hg
  have hk : keepCost X Z ε = ε + (2 / (Fintype.card X : ℝ≥0∞) + 2 / (Fintype.card Z : ℝ≥0∞)) := by
    unfold keepCost
    ring
  rw [hk] at h
  exact closeG (3 * 920) _ two_mul_half42 calls_le keccak_small_a keccak_small_c h

/-- **The judge's winning leaves off terminal contact `C`, against the shadow event.** -/
theorem judge_credit_shadow (hπ : PermGood π 18) {F : Hw X Z}
    {structTgt : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X →
      Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X → Bool}
    {d : letI := p.params; Multiset ForsPrice.View}
    (C : Set (Store p M)) (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (I : Store p M → Prop)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (Shadow.shadowBad π (2 ^ 79) F structTgt covTail d ∪ C) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic (2 ^ 72)) ρ.matrix) :
    letI := p.params
    (∑' r, Cut.wt (Cut.retain {x | x.2 ∉ C} (((oracle p m₀).run₂ .instruments
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o)).post ρ r)) *
          Won.indicator 1 r) ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (Shadow.shadowBad π (2 ^ 79) F structTgt covTail d) ρ)
        (6 * Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) d * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12)
        ((2 ^ 42)⁻¹) := by
  let := p.params
  refine judge_credit π p P T y f m₀ o _ C (fun W m ↦ Shadow.upClosed_slice_shadowBad W m)
    (N := 2 ^ 79 - 2) (t := 2 ^ 72) (Event.qrpmRate_ne_top _ d) (fun W m ↦ ?_) (by norm_num) Inv
    I hx ρ hs hg
  rw [show (2 ^ 79 - 2 + 1 : ℕ) = 2 ^ 79 - 1 by norm_num]
  exact Shadow.freshBound_slice_shadowBad hπ (2 ^ 79 - 1) W m

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
