module

public import Proof.Qrpm.Assembly.FixedTrialDigest
public import Proof.Qrpm.Assembly.EligiblePerm

@[expose] public section

/-!
# The static trial package: `StaticOK`, failing for at most `2^-63`

Fix the profile, the private material `(P, T)` (graph material `M = material p P T`, public
parameter `M.P`, graph data `publicData (lab M y)`, `H_msg` public pair `(P, rootBytes p y)`). For
`π`, coordinates `y`, the joint key `f = (K0, K0')` and the trial projections `k`, `k'`, `h`,
`StaticOK π p P T y f k k' h` asks:

1. no frozen overlap: `¬KHit`, `¬K'Hit`, `¬HHit` (`FixedTrialFrozen`);
2. distinct trial `ξ` and trial caps: `XiInj`, `CapInj`;
3. the trial table `keccakAt π k k' h` is committed;
4. no trial `ξ` is the frozen `k'` row `rateOut K0 π (hmIn P root d)` of **any** digest label
   (`DigK'`);
5. at most `2^55` digest labels have their frozen cap `capCell K0 K0' π (hmIn P root d)` on a trial
   cap.

**(4) by averaging over `π`** (`avg_digK'_le`): for fixed `k`, `K0` and public data, a trial and a
label enter `π` at distinct points (their rates differ: `hmIn_fst_ne_trialRate`), so they share
their output rate for at most `|Z| / (|X × Z| - 1) ≤ 2^-1087` of `π` (`Load.avg_perm_rate_le`); a
union over `2^50 · 2^480` pairs costs at most `2^-557`.

**(5) deterministically** (`FixedTrial.card_hits_hmsg_le`): under `HCapLoad18` each of the at most
`2^50` trial caps carries at most eighteen digest labels, so at most `18 · 2^50 ≤ 2^55` labels hit.

**The package** (`avg_static_le`, per profile `avg_staticOK_profile`): over uniform
`(π, y, f, k, k', h)`, `StaticOK` fails under `PermGood π 18` and `HCapLoad18` (used for (5) only) for
at most seven terms of `2^-66`, below `8 · 2^-66 = 2^-63`. The probability of `¬HCapLoad18` and of
`¬PermGood π 18` are separate.
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Completeness TargetSum leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit
open leanSphincs.Spec (Bytes N)

/-! ### Six nested averages -/

section avg6

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F]

/-- Six nested uniform averages. -/
noncomputable def avg6 (g : A → B → C → D → E → F → ℝ≥0∞) : ℝ≥0∞ :=
  avg fun a ↦ avg fun b ↦ avg fun c ↦ avg fun d ↦ avg fun e ↦ avg fun x ↦ g a b c d e x

theorem avg6_mono {g g' : A → B → C → D → E → F → ℝ≥0∞}
    (h : ∀ a b c d e x, g a b c d e x ≤ g' a b c d e x) : avg6 g ≤ avg6 g' :=
  avg_mono fun a ↦ avg_mono fun b ↦ avg_mono fun c ↦ avg_mono fun d ↦ avg_mono fun e ↦
    avg_mono fun x ↦ h a b c d e x

theorem avg6_add (g g' : A → B → C → D → E → F → ℝ≥0∞) :
    avg6 (fun a b c d e x ↦ g a b c d e x + g' a b c d e x) = avg6 g + avg6 g' := by
  simp only [avg6, avg_add]

end avg6

theorem inv_two_pow_le {a b : ℕ} (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)

/-! ### (4): the digest `k'` rows, averaged over `π` -/

theorem two_le_card_state : 2 ≤ Fintype.card (X × Z) :=
  Fintype.one_lt_card_iff.2 ⟨(0, 0), (fun _ ↦ 1, 0), fun e ↦ by
    have h := congrFun (congrArg Prod.fst e) 0
    exact absurd h (by decide)⟩

/-- `|Z| / (|X × Z| - 1) ≤ 2^-1087`. -/
theorem rateBeta_le :
    (Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card (X × Z) - 1 = c := ⟨_, rfl⟩
  rw [hc]
  have h3 : ((Fintype.card (X × Z) : ℕ) : ℝ≥0∞) ≤ 2 * (c : ℝ≥0∞) := by
    have h2 := two_le_card_state
    have : Fintype.card (X × Z) ≤ 2 * c := by omega
    exact_mod_cast this
  rw [Live.card_keccak, Nat.cast_pow, Nat.cast_ofNat, show (1600 : ℕ) = 1599 + 1 from rfl,
    pow_succ'] at h3
  have ht : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top
  have h1 : (2 : ℝ≥0∞) ^ (512 + 1087) ≤ (c : ℝ≥0∞) :=
    calc (2 : ℝ≥0∞) ^ (512 + 1087) = 2⁻¹ * (2 * (2 : ℝ≥0∞) ^ 1599) := by
          rw [← mul_assoc, ht, one_mul]
      _ ≤ 2⁻¹ * (2 * (c : ℝ≥0∞)) := mul_le_mul' le_rfl h3
      _ = (c : ℝ≥0∞) := by rw [← mul_assoc, ht, one_mul]
  calc (Fintype.card Z : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹
      ≤ 2 ^ 512 * ((2 : ℝ≥0∞) ^ (512 + 1087))⁻¹ := by
        rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 h1)
    _ = ((2 : ℝ≥0∞) ^ 1087)⁻¹ := Load.two_pow_mul_inv 512 1087

theorem card_lab_le : Fintype.card Load.Lab ≤ 2 ^ 480 := by
  have h := Load.card_lab
  exact_mod_cast h.le

section scheme

variable [Params]

/-- (4) Some trial `ξ` is the frozen `k'` row of some digest label. -/
def DigK' (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k : X → Z)
    (Pb root : Bytes) (K0 : X → Z) : Prop :=
  ∃ q ∈ trials, ∃ d : Load.Lab, trialXi P data π k q.1 q.2 = Load.rateOut K0 π (Load.hmIn Pb root d)

/-- **(4) averaged over `π`**: for fixed `k`, `K0` and public data, at most `2^-557`. -/
theorem avg_digK'_le (P : PublicParameter) (data : PublicData) (k : X → Z) {Pb root : Bytes}
    (hP : Pb.length = N) (hr : root.length = N) (K0 : X → Z) (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (DigK' P data π k Pb root K0)) ≤
      ((2 : ℝ≥0∞) ^ 557)⁻¹ := by
  have hpair : ∀ q ∈ trials, ∀ d : Load.Lab, avg (fun π : Equiv.Perm (X × Z) ↦
      flag (trialXi P data π k q.1 q.2 = Load.rateOut K0 π (Load.hmIn Pb root d))) ≤
      ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
    intro q _ d
    simp only [trialXi_eq, Load.rateOut]
    refine (Load.avg_perm_rate_le ?_ two_le_card_state).trans rateBeta_le
    intro e
    exact hmIn_fst_ne_trialRate P data q.1 q.2 hP hr d (congrArg Prod.fst e).symm
  have hlen : #trials * Fintype.card Load.Lab ≤ 2 ^ 530 :=
    calc #trials * Fintype.card Load.Lab ≤ 2 ^ 50 * 2 ^ 480 :=
          Nat.mul_le_mul (card_trials_le hkeys) card_lab_le
      _ = 2 ^ 530 := by rw [← pow_add]
  refine (avg_flag_exists2_le trials _ hpair).trans ?_
  calc (#trials : ℝ≥0∞) * (Fintype.card Load.Lab * ((2 : ℝ≥0∞) ^ 1087)⁻¹)
      = ((#trials * Fintype.card Load.Lab : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
        push_cast
        ring
    _ ≤ ((2 : ℝ≥0∞) ^ 557)⁻¹ := natCast_mul_inv_le (m := 530) hlen (by norm_num)

/-! ### The package -/

variable (M : Mat)

/-- **The static trial conditions** at the graph's public data, for the `H_msg` pair `(Pb, rt)`. -/
def StaticOKAt (Pb rt : Bytes) (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)
    (k k' : X → Z) (h : Z → X) : Prop :=
  ¬KHit M y M.P (GraphView.publicData (lab M y)) ∧
  ¬K'Hit M π y f M.P (GraphView.publicData (lab M y)) k ∧
  ¬HHit M π y f M.P (GraphView.publicData (lab M y)) k k' ∧
  XiInj M.P (GraphView.publicData (lab M y)) π k ∧
  CapInj M.P (GraphView.publicData (lab M y)) π k k' ∧
  Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h) ∧
  ¬DigK' M.P (GraphView.publicData (lab M y)) π k Pb rt (keys f).1 ∧
  #(hits M.P (GraphView.publicData (lab M y)) π
    (fun d : Load.Lab ↦ Load.capCell (keys f).1 (keys f).2 π (Load.hmIn Pb rt d)) k k') ≤ 2 ^ 55

variable (Pb : Bytes) (root : (Round → X) → Bytes)

/-- Pointwise: a guarded failure is one of seven events; the hit count holds deterministically
under `HCapLoad18`. -/
theorem flag_static_le (hkeys : keyBound ≤ 2 ^ 31) (π : Equiv.Perm (X × Z)) (y : Round → X)
    (f : JointKey) (k k' : X → Z) (h : Z → X) :
    flag (PermGood π 18 ∧ Load.HCapLoad18 Pb (root y) (keys f).1 (keys f).2 π ∧
      ¬StaticOKAt M Pb (root y) π y f k k' h) ≤
    flag (KHit M y M.P (GraphView.publicData (lab M y))) +
    (flag (PermGood π 18 ∧ K'Hit M π y f M.P (GraphView.publicData (lab M y)) k) +
    (flag (HHit M π y f M.P (GraphView.publicData (lab M y)) k k') +
    (flag (PermGood π 18 ∧ ¬XiInj M.P (GraphView.publicData (lab M y)) π k) +
    (flag (¬CapInj M.P (GraphView.publicData (lab M y)) π k k') +
    (flag (CapInj M.P (GraphView.publicData (lab M y)) π k k' ∧
      ¬Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h)) +
    flag (DigK' M.P (GraphView.publicData (lab M y)) π k Pb (root y) (keys f).1)))))) := by
  refine (flag_mono fun hg ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add le_rfl
    ((flag_or_le _ _).trans (add_le_add le_rfl ((flag_or_le _ _).trans (add_le_add le_rfl
    ((flag_or_le _ _).trans (add_le_add le_rfl ((flag_or_le _ _).trans (add_le_add le_rfl
    (flag_or_le _ _)))))))))))
  unfold StaticOKAt at hg
  obtain ⟨hpg, hcl, hn⟩ := hg
  by_contra hc
  simp only [not_or, not_and, not_not] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  exact hn ⟨c1, c2 hpg, c3, c4 hpg, c5, c6 c5, c7,
    card_hits_hmsg_le M.P (GraphView.publicData (lab M y)) π hcl k k' hkeys⟩

variable {M}

theorem term1_le_slack :
    (#trials : ℝ≥0∞) * (Fintype.card Round * ((18 : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹)) ≤
      frozenSlack :=
  le_self_add

theorem term2_le_slack :
    (#trials : ℝ≥0∞) * (Fintype.card Round * (Fintype.card Z : ℝ≥0∞)⁻¹) ≤ frozenSlack :=
  le_self_add.trans le_add_self

theorem frozenSlack_le66 (hkeys : keyBound ≤ 2 ^ 31) (hR : Fintype.card Round ≤ 2 ^ 76) :
    frozenSlack ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
  have i : ((2 : ℝ≥0∞) ^ 76)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 74)⁻¹ := inv_two_pow_le (by norm_num)
  calc frozenSlack ≤ ((2 : ℝ≥0∞) ^ 76)⁻¹ + (((2 : ℝ≥0∞) ^ 76)⁻¹ +
        (((2 : ℝ≥0∞) ^ 76)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹)) := frozenSlack_le hkeys hR
    _ ≤ ((2 : ℝ≥0∞) ^ 74)⁻¹ + (((2 : ℝ≥0∞) ^ 74)⁻¹ +
        (((2 : ℝ≥0∞) ^ 74)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹)) :=
        add_le_add i (add_le_add i (add_le_add i le_rfl))
    _ = 2 ^ 2 * ((2 : ℝ≥0∞) ^ (2 + 72))⁻¹ := by ring
    _ = ((2 : ℝ≥0∞) ^ 72)⁻¹ := Load.two_pow_mul_inv 2 72
    _ ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ := inv_two_pow_le (by norm_num)

variable (M)

/-- **The static package fails for at most `2^-63`** over uniform `(π, y, f, k, k', h)`, under
`PermGood π 18` and `HCapLoad18` at the frozen keys. -/
theorem avg_static_le (hP : Pb.length = N) (hr : ∀ y, (root y).length = N)
    (hkeys : keyBound ≤ 2 ^ 31) (hR : Fintype.card Round ≤ 2 ^ 76) :
    avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
        (h : Z → X) ↦ flag (PermGood π 18 ∧ Load.HCapLoad18 Pb (root y) (keys f).1 (keys f).2 π ∧
          ¬StaticOKAt M Pb (root y) π y f k k' h)) ≤ ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
  have hS := frozenSlack_le66 hkeys hR
  -- (1) K
  have T1 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (KHit M y M.P (GraphView.publicData (lab M y)))) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    have hZX : (Fintype.card Z : ℝ≥0∞) ≤ Fintype.card X := by
      rw [Load.card_capacity, Load.card_rate, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ ?_
    simp only [avg_const]
    refine (avg_kHit_le M (fun _ ↦ M.P) (fun y ↦ GraphView.publicData (lab M y))
      (fun _ _ _ ↦ rfl) (fun _ _ e ↦ by rw [e])).trans ?_
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hZX))).trans
      (term2_le_slack.trans hS)
  -- (1) K'
  have T2 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (PermGood π 18 ∧ K'Hit M π y f M.P (GraphView.publicData (lab M y)) k)) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ avg_le fun (y : Round → X) ↦
      avg_le fun (f : JointKey) ↦ ?_
    simp only [avg_const]
    by_cases hpg : PermGood π 18
    · exact (avg_mono fun (k : X → Z) ↦ flag_mono fun h ↦ h.2).trans
        ((avg_k'Hit_le hpg).trans (term1_le_slack.trans hS))
    · exact (avg_le fun (k : X → Z) ↦ (flag_false fun h ↦ hpg h.1).le).trans zero_le
  -- (1) H
  have T3 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (HHit M π y f M.P (GraphView.publicData (lab M y)) k k')) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ avg_le fun (y : Round → X) ↦
      avg_le fun (f : JointKey) ↦ avg_le fun (k : X → Z) ↦ ?_
    simp only [avg_const]
    exact (avg_hHit_le k).trans (term2_le_slack.trans hS)
  -- (2) XiInj
  have T4 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (PermGood π 18 ∧ ¬XiInj M.P (GraphView.publicData (lab M y)) π k)) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ avg_le fun (y : Round → X) ↦
      avg_le fun (f : JointKey) ↦ ?_
    simp only [avg_const]
    by_cases hpg : PermGood π 18
    · exact (avg_mono fun (k : X → Z) ↦ flag_mono fun h ↦ h.2).trans
        ((avg_not_xiInj_le (G := 18) (by norm_num) hpg.rate hkeys).trans
          (inv_two_pow_le (by norm_num)))
    · exact (avg_le fun (k : X → Z) ↦ (flag_false fun h ↦ hpg h.1).le).trans zero_le
  -- (2) CapInj
  have T5 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (¬CapInj M.P (GraphView.publicData (lab M y)) π k k')) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ avg_le fun (y : Round → X) ↦
      avg_le fun (f : JointKey) ↦ avg_le fun (k : X → Z) ↦ ?_
    simp only [avg_const]
    exact (avg_not_capInj_le hkeys).trans (inv_two_pow_le (by norm_num))
  -- (3) Committed
  have T6 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (CapInj M.P (GraphView.publicData (lab M y)) π k k' ∧
        ¬Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h))) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    refine avg_le fun (π : Equiv.Perm (X × Z)) ↦ avg_le fun (y : Round → X) ↦ avg_le fun (f : JointKey) ↦ avg_le fun (k : X → Z) ↦ avg_le fun (k' : X → Z) ↦ ?_
    by_cases hc : CapInj M.P (GraphView.publicData (lab M y)) π k k'
    · exact (avg_mono fun (_ : Z → X) ↦ flag_mono fun h ↦ h.2).trans
        ((avg_not_committed_le_budget hc).trans
        ((budget_le74 (card_activeKeys_le.trans hkeys)).trans (inv_two_pow_le (by norm_num))))
    · exact (avg_le fun (_ : Z → X) ↦ (flag_false fun h ↦ hc h.1).le).trans zero_le
  -- (4) digest k' rows, over π
  have T7 : avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
      (h : Z → X) ↦ flag (DigK' M.P (GraphView.publicData (lab M y)) π k Pb (root y) (keys f).1)) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
    calc avg6 (fun (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) (k k' : X → Z)
          (h : Z → X) ↦ flag (DigK' M.P (GraphView.publicData (lab M y)) π k Pb (root y)
            (keys f).1))
        ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
            avg fun k : X → Z ↦
              flag (DigK' M.P (GraphView.publicData (lab M y)) π k Pb (root y) (keys f).1)) := by
          simp only [avg6, avg_const]
          exact le_rfl
      _ = avg (fun y : Round → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
            avg fun π : Equiv.Perm (X × Z) ↦
              flag (DigK' M.P (GraphView.publicData (lab M y)) π k Pb (root y) (keys f).1)) :=
          (avg_comm _).trans (avg_congr fun y ↦ (avg_comm _).trans
            (avg_congr fun f ↦ avg_comm _))
      _ ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ := avg_le fun (y : Round → X) ↦ avg_le fun (f : JointKey) ↦ avg_le fun (k : X → Z) ↦
          (avg_digK'_le _ _ k hP (hr y) _ hkeys).trans (inv_two_pow_le (by norm_num))
  calc _ ≤ _ := avg6_mono (flag_static_le M Pb root hkeys)
    _ = _ := by simp only [avg6_add]
    _ ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ +
          (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ +
            ((2 : ℝ≥0∞) ^ 66)⁻¹))))) :=
        add_le_add T1 (add_le_add T2 (add_le_add T3 (add_le_add T4 (add_le_add T5
          (add_le_add T6 T7)))))
    _ ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ +
          (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ + (((2 : ℝ≥0∞) ^ 66)⁻¹ +
            ((2 : ℝ≥0∞) ^ 66)⁻¹))))) + ((2 : ℝ≥0∞) ^ 66)⁻¹ := le_self_add
    _ = 2 ^ 3 * ((2 : ℝ≥0∞) ^ (3 + 63))⁻¹ := by ring
    _ = ((2 : ℝ≥0∞) ^ 63)⁻¹ := Load.two_pow_mul_inv 3 63

end scheme

/-! ### Per profile -/

/-- **`StaticOK`** at the material `(P, T)` of profile `p`: the graph material `material p P T`,
its public data at the labels of `y`, and the `H_msg` pair `(P, rootBytes p y)`. -/
def StaticOK (π : Equiv.Perm (X × Z)) (p : Spec.Profile) (P : Private.Word) (T : Private.Table)
    (y : @Round p.params → X) (f : JointKey) (k k' : X → Z) (h : Z → X) : Prop :=
  letI := p.params
  StaticOKAt (Core.material p P T) P.toList (GraphLabels.rootBytes p y) π y f k k' h

/-- **Per profile: `StaticOK` fails for at most `2^-63`** of `(π, y, f, k, k', h)`, under
`PermGood π 18` and `HCapLoad18 P (rootBytes p y) K0 K0' π`. -/
theorem avg_staticOK_profile (p : Spec.Profile) (P : Private.Word) (T : Private.Table) :
    letI := p.params
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
        flag (PermGood π 18 ∧
          Load.HCapLoad18 P.toList (GraphLabels.rootBytes p y) (keys f).1 (keys f).2 π ∧
          ¬StaticOK π p P T y f k k' h)) ≤ ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
  let _ := p.params
  have hP : P.toList.length = N := by rw [Vector.length_toList]; rfl
  have hr : ∀ y : Round → X, (GraphLabels.rootBytes p y).length = N :=
    fun _ ↦ (bytesLE_length _ _).trans hashBytes_eq
  exact avg_static_le (Core.material p P T) P.toList (GraphLabels.rootBytes p) hP hr
    (keyBound_profile_le p) (Load.round_count p)

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
