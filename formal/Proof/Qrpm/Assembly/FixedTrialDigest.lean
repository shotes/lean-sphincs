module

public import Proof.Qrpm.Assembly.FixedTrialFrozen
public import Proof.Qrpm.Assembly.Sparse
public import Proof.Quantum.Stopped.Kept

@[expose] public section

/-!
# Digest labels meeting the trial caps, and trial `ξ` meeting the digest `k'` rows

Fix the public pair `(Pb, root)`, the frozen keys `(K0, K0')` (of the joint key `f`) and `π`. A
digest label `d ∈ Lab` (`2^480` of them) reads `h` at `capCell K0 K0' π (hmIn Pb root d)` and `k'` at
`rateOut K0 π (hmIn Pb root d)`. The honest trials, with independent fresh projections `k`, `k'`,
read `k'` at `trialXi P data π k` and `h` at `trialCap P data π k k'`.

* **Distinct `ξ`** (`avg_not_xiInj_le`): for `π` with at most `G ≤ 2^18` capacities per
  rate-to-rate column (`Thin π`: `G = 4`; `PermGood π 18`: `G = 18`), the `ξ` of the at most `2^50`
  active trials collide for at most `2^100 · 2^18 / 2^512 = 2^-394` of `k` (distinct trials have
  distinct rates, so distinct `k` cells).
* **Few digest labels on the trial caps, deterministically** (`card_hits_le`, `card_hits_le55`,
  `card_hits_hmsg_le`): with at most `G` labels per cap (`HCapLoad18 Pb root K0 K0' π`, from
  `HwLoad2`/`HStatic18`: `G = 18`), the labels whose cap is some trial cap number at most
  `G · #trials`; for eighteen per cap and at most `2^50` trials, at most `18 · 2^50 ≤ 2^55`. No
  probability over `(k, k')` and no failure branch.
* **`K'` overlap with the digest `k'` rows, direct union** (`avg_xiHit_digest_le`): for a finite set
  `Ls` of labels, some trial `ξ` is some `rateOut K0 π (hmIn Pb root d)`, `d ∈ Ls`, for at most
  `#trials · #Ls · G / 2^512` of `k`.
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Completeness TargetSum leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

/-! ### Fresh cells -/

/-- **One cell against a function of the others**, at most `G` preimages per value. -/
theorem avg_flag_cell_le {G : ℕ} (a : X) (φ : Z → X) (g : (X → Z) → X)
    (hg : ∀ k v, g (Function.update k a v) = g k)
    (hφ : ∀ ξ, #(univ.filter fun z ↦ φ z = ξ) ≤ G) :
    avg (fun k : X → Z ↦ flag (φ (k a) = g k)) ≤ (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  rw [Stopped.avg_update a, avg_comm]
  refine avg_le fun k ↦ ?_
  simp only [Function.update_self, hg]
  rw [Load.avg_flag_eq_card, mul_comm]
  exact mul_le_mul' (by exact_mod_cast hφ (g k)) le_rfl

section scheme

variable [Params] (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z))

/-- The `ξ` of the active trials are distinct. -/
def XiInj (k : X → Z) : Prop :=
  ∀ q ∈ trials, ∀ q' ∈ trials, trialXi P data π k q.1 q.2 = trialXi P data π k q'.1 q'.2 → q = q'

theorem length_pairs_le (hkeys : keyBound ≤ 2 ^ 31) :
    (((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℕ) : ℝ≥0∞) ≤
      2 ^ 100 := by
  have h1 : (trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length ≤ 2 ^ 100 := by
    rw [length_toList, card_product]
    calc #trials * #trials ≤ 2 ^ 50 * 2 ^ 50 :=
          Nat.mul_le_mul (card_trials_le hkeys) (card_trials_le hkeys)
      _ = 2 ^ 100 := by rw [← pow_add]
  exact_mod_cast h1

variable {P data π}

/-- Distinct active trials have distinct rates. -/
theorem trialRate_ne {q q' : OtsKey × ℕ} (hq : q ∈ trials) (hq' : q' ∈ trials) (hne : q ≠ q') :
    trialRate P data q.1 q.2 ≠ trialRate P data q'.1 q'.2 := fun e ↦
  hne (Prod.ext (trialRate_inj P data ((mem_trials).1 hq).2 ((mem_trials).1 hq').2 e).1
    (trialRate_inj P data ((mem_trials).1 hq).2 ((mem_trials).1 hq').2 e).2)

/-- **The `ξ` collide for at most `#pairs · G / |Z|` of `k`.** -/
theorem avg_not_xiInj_le' {G : ℕ} (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G) :
    avg (fun k : X → Z ↦ flag (¬XiInj P data π k)) ≤
      ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
  let L := (trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList
  have hpair : ∀ qq : (OtsKey × ℕ) × (OtsKey × ℕ), avg (fun k : X → Z ↦ flag (qq ∈ L ∧
      qq.1 ≠ qq.2 ∧ trialXi P data π k qq.1.1 qq.1.2 = trialXi P data π k qq.2.1 qq.2.2)) ≤
      (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    intro qq
    by_cases hm : qq ∈ L ∧ qq.1 ≠ qq.2
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_toList.1 hm.1)
      have hx := trialRate_ne (P := P) (data := data) h1 h2 hm.2
      refine (avg_mono fun k ↦ flag_mono fun h ↦ h.2.2).trans ?_
      simp only [trialXi_eq]
      exact avg_flag_cell_le (trialRate P data qq.1.1 qq.1.2)
        (fun z ↦ (π (trialRate P data qq.1.1 qq.1.2, z)).1)
        (fun k ↦ (π (trialRate P data qq.2.1 qq.2.2, k (trialRate P data qq.2.1 qq.2.2))).1)
        (fun k v ↦ by rw [Function.update_of_ne (Ne.symm hx)]) (hrate _)
    · refine (avg_le fun k ↦ (flag_false fun h ↦ hm ⟨h.1, h.2.1⟩).le).trans zero_le
  refine le_trans (avg_mono fun k ↦ flag_mono fun hn ↦ ?_) (avg_flag_list L _ hpair)
  simp only [XiInj, not_forall] at hn
  obtain ⟨q, hq, q', hq', he, hne⟩ := hn
  have hm : (q, q') ∈ L := mem_toList.2 (mem_product.2 ⟨hq, hq'⟩)
  exact ⟨(q, q'), hm, hm, hne, he⟩

/-- **Distinct `ξ` except for `2^-394` of `k`**, at most `G ≤ 2^18` per column. -/
theorem avg_not_xiInj_le {G : ℕ} (hG : G ≤ 2 ^ 18)
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun k : X → Z ↦ flag (¬XiInj P data π k)) ≤ ((2 : ℝ≥0∞) ^ 394)⁻¹ := by
  refine (avg_not_xiInj_le' hrate).trans ?_
  have hZ : (Fintype.card Z : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 512 := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  calc ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)
      ≤ 2 ^ 100 * ((G : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
        rw [hZ]
        exact mul_le_mul' (length_pairs_le hkeys) le_rfl
    _ = ((2 ^ 100 * G : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by push_cast; ring
    _ ≤ ((2 : ℝ≥0∞) ^ 394)⁻¹ := natCast_mul_inv_le (m := 118)
        ((Nat.mul_le_mul le_rfl hG).trans_eq (by rw [← pow_add])) (by norm_num)

/-! ### Digest labels on the trial caps -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (C : Λ → Z)

variable (P data π) in
/-- The labels whose cap is some trial cap. -/
def hits (k k' : X → Z) : Finset Λ :=
  univ.filter fun d ↦ ∃ q ∈ trials, C d = trialCap P data π k k' q.1 q.2

variable {C}

/-- **The hits number at most `G` per trial**, at most `G` labels per cap: every hit lies in the
labels of the cap of some trial. -/
theorem card_hits_le {G : ℕ} (k k' : X → Z) (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ G) :
    #(hits P data π C k k') ≤ G * #trials := by
  calc #(hits P data π C k k')
      ≤ #(trials.biUnion fun q ↦ univ.filter fun d ↦ C d = trialCap P data π k k' q.1 q.2) :=
        card_le_card fun d hd ↦ by
          obtain ⟨q, hq, e⟩ := (mem_filter.1 hd).2
          exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, e⟩⟩
    _ ≤ ∑ q ∈ trials, #(univ.filter fun d ↦ C d = trialCap P data π k k' q.1 q.2) :=
        card_biUnion_le
    _ ≤ ∑ _q ∈ trials, G := sum_le_sum fun q _ ↦ hload _
    _ = G * #trials := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **At most `2^55` hits**, deterministically: at most eighteen labels per cap and at most `2^50`
trials. -/
theorem card_hits_le55 (k k' : X → Z) (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ 18)
    (hkeys : keyBound ≤ 2 ^ 31) : #(hits P data π C k k') ≤ 2 ^ 55 :=
  (card_hits_le k k' hload).trans
    ((Nat.mul_le_mul (show 18 ≤ 2 ^ 5 by norm_num) (card_trials_le hkeys)).trans_eq
      (by rw [← pow_add]))

/-! ### The `H_msg` labels -/

variable (P data π) in
open Model Spec Private Keccak Load in
/-- **The `H_msg` labels at the frozen keys**: with `HCapLoad18` at `(K0, K0')`, for every `(k, k')`
at most `2^55` digest labels have their frozen cap on a trial cap. -/
theorem card_hits_hmsg_le {Pb root : Bytes} {K0 K0' : X → Z} (hload : HCapLoad18 Pb root K0 K0' π)
    (k k' : X → Z) (hkeys : keyBound ≤ 2 ^ 31) :
    #(hits P data π (fun d : Lab ↦ capCell K0 K0' π (hmIn Pb root d)) k k') ≤ 2 ^ 55 :=
  card_hits_le55 k k' hload hkeys

/-! ### `K'` overlap with the digest `k'` rows -/

/-- **Direct union**: some trial `ξ` lies in a set `S` of rates for at most `#trials · #S · G/|Z|`
of `k`. -/
theorem avg_xiHit_le {G : ℕ} (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    (S : Finset X) :
    avg (fun k : X → Z ↦ flag (∃ q ∈ trials, trialXi P data π k q.1 q.2 ∈ S)) ≤
      (#trials : ℝ≥0∞) * ((#S : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  let L := (trials ×ˢ S : Finset ((OtsKey × ℕ) × X)).toList
  have hpair : ∀ qs : (OtsKey × ℕ) × X, avg (fun k : X → Z ↦ flag (qs ∈ L ∧
      trialXi P data π k qs.1.1 qs.1.2 = qs.2)) ≤ (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    intro qs
    refine (avg_mono fun k ↦ flag_mono fun h ↦ h.2).trans ?_
    simp only [trialXi_eq]
    exact avg_flag_cell_le (trialRate P data qs.1.1 qs.1.2)
      (fun z ↦ (π (trialRate P data qs.1.1 qs.1.2, z)).1) (fun _ ↦ qs.2) (fun _ _ ↦ rfl)
      (hrate _)
  refine le_trans (avg_mono fun k ↦ flag_mono fun hn ↦ ?_) ((avg_flag_list L _ hpair).trans_eq ?_)
  · obtain ⟨q, hq, hs⟩ := hn
    have hm : (q, trialXi P data π k q.1 q.2) ∈ L := mem_toList.2 (mem_product.2 ⟨hq, hs⟩)
    exact ⟨_, hm, hm, rfl⟩
  · rw [length_toList, card_product]
    push_cast
    ring

open Model Spec Private Keccak Load in
/-- **The digest `k'` rows at the frozen `K0`**: for a finite set `Ls` of digest labels, some trial
`ξ` is the `k'` cell of a label of `Ls` for at most `#trials · #Ls · G / |Z|` of `k`. -/
theorem avg_xiHit_digest_le {G : ℕ}
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G) (Pb root : Bytes)
    (K0 : X → Z) (Ls : Finset Lab) :
    avg (fun k : X → Z ↦ flag (∃ q ∈ trials, ∃ d ∈ Ls,
      trialXi P data π k q.1 q.2 = rateOut K0 π (hmIn Pb root d))) ≤
      (#trials : ℝ≥0∞) * ((#Ls : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  refine le_trans (avg_mono fun k ↦ flag_mono fun h ↦ ?_)
    ((avg_xiHit_le (P := P) (data := data) hrate
      (Ls.image fun d ↦ rateOut K0 π (hmIn Pb root d))).trans
      (mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast card_image_le) le_rfl)))
  obtain ⟨q, hq, d, hd, e⟩ := h
  exact ⟨q, hq, mem_image.2 ⟨d, hd, e.symm⟩⟩

end scheme

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
