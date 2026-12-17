module

public import Proof.Qrpm.Assembly.FixedTrialCommit
public import Proof.Qrom.Tables
public import Proof.Quantum.Games.Observe

@[expose] public section

/-!
# Injective trial caps over `k'`, and the commitment bound over `(k', h)`

For fixed `π` and `k`, the cap of a trial is `κ = z + k' ξ` with `(ξ, z) = π (x, k x)` at the trial
rate `x`. Distinct trials have distinct rates (`trialRate_inj`), hence distinct `(ξ, z)`:

* equal `ξ` give distinct `z`, so never equal caps;
* distinct `ξ` give equal caps for exactly a `1 / |Z|` share of `k'` (`avg_flag_pair_le`).

A union over the at most `2^100` ordered pairs of the at most `2^50` active trials
(`card_trials_le`): **the caps fail to be injective for at most `2^100 / 2^512 = 2^-412` of `k'`**
(`avg_not_capInj_le`). With the fixed-`k'` bound (`avg_not_committed_le`), a uniform `(k', h)`
gives an actual Keccak-256 table that is not committed with probability at most
`2^-412 + 2^-73` (`avg_not_committed_keys_le`, per profile `avg_not_committed_keys_profile`).
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Completeness TargetSum leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

/-! ### One pair of cells of `k'` -/

/-- **Two distinct cells**: `z + g a = z' + g b` for at most a `1 / |Z|` share of `g`. -/
theorem avg_flag_pair_le {a b : X} (hab : a ≠ b) (z z' : Z) :
    avg (fun g : X → Z ↦ flag (z + g a = z' + g b)) ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have e : avg (fun g : X → Z ↦ avg fun v : Z ↦
      flag (z + (g + Pi.single a v : X → Z) a = z' + (g + Pi.single a v : X → Z) b)) =
      avg (fun g : X → Z ↦ flag (z + g a = z' + g b)) := by
    have e1 : ∀ v : Z, avg (fun g : X → Z ↦
        flag (z + (g + Pi.single a v : X → Z) a = z' + (g + Pi.single a v : X → Z) b)) =
        avg (fun g : X → Z ↦ flag (z + g a = z' + g b)) := fun v ↦ by
      have h := avg_equiv (Equiv.addRight (Pi.single a v : X → Z))
        fun g : X → Z ↦ flag (z + g a = z' + g b)
      simp only [Equiv.coe_addRight] at h
      exact h
    rw [avg_comm, avg_congr e1, avg_const]
  rw [← e]
  refine avg_le fun g ↦ Qrom.avg_flag_le_inv_card _ fun v v' hv hv' ↦ ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab),
    add_zero] at hv hv'
  have h2 := hv.trans hv'.symm
  rwa [_root_.add_right_inj, _root_.add_right_inj] at h2

section scheme

variable [Params] (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k : X → Z)

/-- The active trials. -/
def trials : Finset (OtsKey × ℕ) := activeKeys ×ˢ range selectionCutoff

theorem card_trials_le (hkeys : keyBound ≤ 2 ^ 31) : #trials ≤ 2 ^ 50 := by
  rw [trials, card_product, card_range]
  calc #activeKeys * selectionCutoff ≤ 2 ^ 31 * 2 ^ 19 :=
        Nat.mul_le_mul (card_activeKeys_le.trans hkeys) le_rfl
    _ = 2 ^ 50 := by norm_num

/-- The capacity after `π` of a trial's round, before `k'`. -/
def trialZ (key : OtsKey) (c : ℕ) : Z := (mid π k (trialRate P data key c, 0)).2

theorem trialCap_eq_z (k' : X → Z) (key : OtsKey) (c : ℕ) :
    trialCap P data π k k' key c = trialZ P data π k key c + k' (trialXi P data π k key c) :=
  rfl

/-- **One pair of distinct trials** has equal caps for at most a `1 / |Z|` share of `k'`. -/
theorem avg_flag_cap_pair_le (q q' : OtsKey × ℕ) (hq : q.2 < selectionCutoff)
    (hq' : q'.2 < selectionCutoff) :
    avg (fun k' : X → Z ↦ flag (q ≠ q' ∧
      trialCap P data π k k' q.1 q.2 = trialCap P data π k k' q'.1 q'.2)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  by_cases hx : trialXi P data π k q.1 q.2 = trialXi P data π k q'.1 q'.2
  · refine le_trans (le_of_eq ?_) zero_le
    refine (avg_congr fun k' ↦ flag_false ?_).trans (avg_const _)
    rintro ⟨hne, he⟩
    obtain ⟨e1, e2⟩ := trialRate_inj P data hq hq' (trialRate_eq_of_xi_cap P data π k k' hx he)
    exact hne (Prod.ext e1 e2)
  · refine le_trans (avg_mono fun k' ↦ flag_mono fun h ↦ ?_)
      (avg_flag_pair_le hx (trialZ P data π k q.1 q.2) (trialZ P data π k q'.1 q'.2))
    exact h.2

variable {P data π k}

/-- **The caps fail to be injective on the active trials for at most `2^-412` of `k'`.** -/
theorem avg_not_capInj_le (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k')) ≤ ((2 : ℝ≥0∞) ^ 412)⁻¹ := by
  let L := (trials ×ˢ trials).toList
  have hsub : ∀ k' : X → Z, ¬CapInj P data π k k' → ∃ qq ∈ L, (qq.1 ≠ qq.2 ∧
      trialCap P data π k k' qq.1.1 qq.1.2 = trialCap P data π k k' qq.2.1 qq.2.2) := by
    intro k' hn
    simp only [CapInj, not_forall] at hn
    obtain ⟨key, hk, key', hk', c, hc, c', hc', he, hne⟩ := hn
    refine ⟨((key, c), (key', c')), mem_toList.2 (mem_product.2
      ⟨mem_product.2 ⟨hk, mem_range.2 hc⟩, mem_product.2 ⟨hk', mem_range.2 hc'⟩⟩), ?_, he⟩
    intro e
    exact hne ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hpair : ∀ qq : (OtsKey × ℕ) × (OtsKey × ℕ),
      avg (fun k' : X → Z ↦ flag (qq ∈ L ∧ (qq.1 ≠ qq.2 ∧
        trialCap P data π k k' qq.1.1 qq.1.2 = trialCap P data π k k' qq.2.1 qq.2.2))) ≤
        (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    intro qq
    by_cases hm : qq ∈ L
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_toList.1 hm)
      refine le_trans (avg_mono fun k' ↦ flag_mono fun h ↦ h.2)
        (avg_flag_cap_pair_le P data π k qq.1 qq.2 (mem_range.1 (mem_product.1 h1).2)
          (mem_range.1 (mem_product.1 h2).2))
    · refine le_trans (le_of_eq ?_) zero_le
      exact (avg_congr fun k' ↦ flag_false fun h ↦ hm h.1).trans (avg_const _)
  have hlen : (L.length : ℝ≥0∞) ≤ 2 ^ 100 := by
    have h1 : L.length ≤ 2 ^ 100 := by
      rw [length_toList, card_product]
      calc #trials * #trials ≤ 2 ^ 50 * 2 ^ 50 :=
            Nat.mul_le_mul (card_trials_le hkeys) (card_trials_le hkeys)
        _ = 2 ^ 100 := by norm_num
    exact_mod_cast h1
  calc avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k'))
      ≤ avg (fun k' : X → Z ↦ flag (∃ qq ∈ L, qq ∈ L ∧ (qq.1 ≠ qq.2 ∧
          trialCap P data π k k' qq.1.1 qq.1.2 = trialCap P data π k k' qq.2.1 qq.2.2))) :=
        avg_mono fun k' ↦ flag_mono fun hn ↦ by
          obtain ⟨qq, hm, h⟩ := hsub k' hn
          exact ⟨qq, hm, hm, h⟩
    _ ≤ L.length * (Fintype.card Z : ℝ≥0∞)⁻¹ := avg_flag_list L _ hpair
    _ ≤ 2 ^ 100 * ((2 : ℝ≥0∞) ^ (100 + 412))⁻¹ := by
        have hZ : (Fintype.card Z : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ (100 + 412))⁻¹ := by
          rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
        rw [hZ]
        exact mul_le_mul' hlen le_rfl
    _ = ((2 : ℝ≥0∞) ^ 412)⁻¹ := Load.two_pow_mul_inv 100 412

/-- **The commitment bound over `(k', h)`** for fixed `π` and `k`. -/
theorem avg_not_committed_keys_le (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun k' : X → Z ↦ avg fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h))) ≤
      ((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  calc avg (fun k' : X → Z ↦ avg fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h)))
      ≤ avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k') + ((2 : ℝ≥0∞) ^ 73)⁻¹) := by
        refine avg_mono fun k' ↦ ?_
        by_cases hinj : CapInj P data π k k'
        · exact (avg_not_committed_le hinj hkeys).trans le_add_self
        · rw [flag_true hinj]
          exact (avg_le fun h ↦ (flag_mono fun _ ↦ trivial).trans_eq (flag_true trivial)).trans
            le_self_add
    _ = avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k')) + ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
        rw [avg_add, avg_const]
    _ ≤ ((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
        add_le_add (avg_not_capInj_le hkeys) le_rfl

end scheme

/-- **Per profile.** -/
theorem avg_not_committed_keys_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k : X → Z),
      avg (fun k' : X → Z ↦ avg fun h : Z → X ↦ flag (¬Committed A data (keccakAt π k k' h))) ≤
        ((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  letI := p.params
  fun _ _ _ _ ↦ avg_not_committed_keys_le (keyBound_profile_le p)

theorem avg_not_capInj_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k : X → Z),
      avg (fun k' : X → Z ↦ flag (¬CapInj A data π k k')) ≤ ((2 : ℝ≥0∞) ^ 412)⁻¹ :=
  letI := p.params
  fun _ _ _ _ ↦ avg_not_capInj_le (keyBound_profile_le p)

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
