module

public import Proof.Qrpm.Multi.Incidence
public import Proof.Qrpm.Multi.Counts
public import Proof.Qrpm.Assembly.FixedTrialStatic

@[expose] public section

/-!
# Digest labels on the trial registry of all users: the `1024 N` surcharge

The trial registry carries at most `N = n · #trials` capacities (`S`). No independence of the
digest labels from that registry is required:

* `card_capLoad_preimage_le`: under cap load `m`, at most `m · #S` labels have their cell in `S`
  (summing the fibers over `S`); `card_trialHits_le`: on `DigestLoad1024`, at most `1024 N` digest
  labels of **all** users have their `h` cell in the registry.
* `trialHits t`: the labels of keys not yet requested with their cell in `S`. A first request for
  `κ` removes exactly its own count `keyHits κ` (`trialHits_update`), a memo hit removes nothing; so
  charging `L u` per such label at its first request costs at most `1024 N L u` in total
  (`trialHits_le`), and `surcharge_le`: `1024 N L u ≤ n 2^-80` for `N ≤ n 2^50`, `L ≤ 2^20`.
* `DigK'J`: some trial middle rate of some user is the reference middle rate of some digest label
  of some user. `avg_digK'J_le`: for fixed `k`, `K0` and data, at most `N D₀ 2^-1087 ≤ n² 2^-557` of
  `π` (a trial and a label always enter `π` at distinct points: their padded lengths differ).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Spec Private QuantumBridge

/-! ## Counting a preimage under a cap load -/

/-- **Under cap load `m` at most `m · #S` labels have their cell in `S`.** -/
theorem card_capLoad_preimage_le {L Z' : Type} [Fintype L] [DecidableEq L] [DecidableEq Z']
    {c : L → Z'} {m : ℕ} (hc : CapLoad m c) (S : Finset Z') :
    #(univ.filter fun a ↦ c a ∈ S) ≤ m * #S := by
  have hsub : (univ.filter fun a ↦ c a ∈ S) ⊆ S.biUnion fun z ↦ univ.filter fun a ↦ c a = z := by
    intro a ha
    exact mem_biUnion.mpr ⟨c a, (mem_filter.mp ha).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ S, #(univ.filter fun a ↦ c a = z) ≤ ∑ _z ∈ S, m := sum_le_sum fun z _ ↦ hc z
    _ = m * #S := by rw [sum_const, smul_eq_mul, mul_comm]

variable {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (S : Finset Z)

/-- **On the global digest load, at most `1024 #S` digest labels of all users have their `h` cell
in the registry `S`.** -/
theorem card_trialHits_le {P root k k' π} (hs : DigestLoad1024 P root k k' π) (S : Finset Z) :
    #(univ.filter fun d : GLab n ↦ capCell k k' π (gIn P root d) ∈ S) ≤ 1024 * #S :=
  card_capLoad_preimage_le hs.2 S

/-- The labels of keys not yet requested with their `h` cell in the registry. -/
def trialHits (t : Keyed.Memo (Keyed.Key n)) : ℕ :=
  #(univ.filter fun d : GLab n ↦ t (gkey d) = none ∧ capCell k k' π (gIn P root d) ∈ S)

/-- The labels of the key `κ` with their `h` cell in the registry. -/
def keyHits (κ : Keyed.Key n) : ℕ :=
  #(univ.filter fun d : GLab n ↦ gkey d = κ ∧ capCell k k' π (gIn P root d) ∈ S)

variable {P root k k' π}

/-- **The remaining allowance is at most `1024 #S`**, at every memo. -/
theorem trialHits_le (hs : DigestLoad1024 P root k k' π) (t : Keyed.Memo (Keyed.Key n)) :
    trialHits P root k k' π S t ≤ 1024 * #S :=
  (card_le_card fun _ hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.2⟩).trans
    (card_trialHits_le hs S)

/-- **A first request removes exactly its own count from the allowance.** -/
theorem trialHits_update {t : Keyed.Memo (Keyed.Key n)} {κ : Keyed.Key n} (ht : t κ = none)
    (w : Word) :
    trialHits P root k k' π S t =
      trialHits P root k k' π S (Function.update t κ (some w)) + keyHits P root k k' π S κ :=
  gfilter_split ht w fun d ↦ capCell k k' π (gIn P root d) ∈ S

/-- The count of key `(i, m)` is user `i`'s count of `m`. -/
theorem keyHits_eq (i : Fin n) (m : Req) :
    keyHits P root k k' π S (i, m) =
      #(univ.filter fun d : Lab ↦ d.1 = m ∧ capCell k k' π (hmIn (P i) (root i) d) ∈ S) :=
  card_key_filter i m fun d ↦ capCell k k' π (gIn P root d) ∈ S

/-- **The charged form**: at a first request the charge `δ · keyHits κ` plus the scaled new
allowance is the scaled old allowance. -/
theorem trialHits_charge {t : Keyed.Memo (Keyed.Key n)} {κ : Keyed.Key n} (ht : t κ = none)
    (w : Word) (δ : ℝ≥0∞) :
    δ * keyHits P root k k' π S κ + δ * trialHits P root k k' π S (Function.update t κ (some w)) =
      δ * trialHits P root k k' π S t := by
  rw [trialHits_update S ht w, Nat.cast_add, mul_add, add_comm]

/-- **The total surcharge**: `1024 N L u ≤ n 2^-80`, for `N ≤ n 2^50` registry capacities and
`L ≤ 2^20`. -/
theorem surcharge_le {N' L : ℕ} (hN : N' ≤ n * 2 ^ 50) (hL : L ≤ 2 ^ 20) :
    1024 * (N' : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ 160) ≤ n * ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  have h1 : (N' : ℝ≥0∞) ≤ n * 2 ^ 50 := by exact_mod_cast hN
  have h2 : (L : ℝ≥0∞) ≤ 2 ^ 20 := by exact_mod_cast hL
  calc 1024 * (N' : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ 160)
      ≤ 2 ^ 10 * (n * 2 ^ 50) * (2 ^ 20 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
        rw [div_eq_mul_inv]
        gcongr
        norm_num
    _ = n * (2 ^ 80 * ((2 : ℝ≥0∞) ^ (80 + 80))⁻¹) := by
        rw [show (80 + 80 : ℕ) = 160 from rfl, show (80 : ℕ) = 10 + 50 + 20 from rfl, pow_add,
          pow_add]
        ring
    _ = _ := by rw [two_pow_mul_inv]

/-! ## Trial middle rates against the digest middle rates of all users -/

section scheme

variable [Params]

open FixedTrial in
/-- **Some trial middle rate of some user is the reference middle rate of some digest label of
some user.** -/
def DigK'J (Pm : Fin n → leanSphincs.PublicParameter) (data : Fin n → leanSphincs.Security.GraphView.PublicData)
    (π : Equiv.Perm (X × Z)) (k : X → Z) (P root : Fin n → Bytes) (K0 : X → Z) : Prop :=
  ∃ q ∈ (univ : Finset (Fin n)) ×ˢ trials, ∃ z : GLab n,
    trialXi (Pm q.1) (data q.1) π k q.2.1 q.2.2 = rateOut K0 π (gIn P root z)

open FixedTrial in
/-- **The global `DigK'` averaged over `π`**: for fixed `k`, `K0`, data and words, at most
`N D₀ 2^-1087 ≤ n² 2^-557` (`N ≤ n 2^50` trials, `D₀ = n 2^480` labels). -/
theorem avg_digK'J_le (Pm : Fin n → leanSphincs.PublicParameter) (data : Fin n → leanSphincs.Security.GraphView.PublicData)
    (k : X → Z) {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (K0 : X → Z)
    (hkeys : leanSphincs.Quantum.Selection.keyBound ≤ 2 ^ 31) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (DigK'J Pm data π k P root K0)) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 557)⁻¹ := by
  have hpair : ∀ q ∈ (univ : Finset (Fin n)) ×ˢ trials, ∀ z : GLab n,
      avg (fun π : Equiv.Perm (X × Z) ↦ flag (trialXi (Pm q.1) (data q.1) π k q.2.1 q.2.2 =
        rateOut K0 π (gIn P root z))) ≤ ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
    intro q _ z
    simp only [trialXi_eq, rateOut]
    refine (avg_perm_rate_le ?_ FixedTrial.two_le_card_state).trans rateBeta_le
    intro e
    exact hmIn_fst_ne_trialRate (Pm q.1) (data q.1) q.2.1 q.2.2 (hP z.1) (hr z.1) z.2
      (congrArg Prod.fst e).symm
  have hS : #((univ : Finset (Fin n)) ×ˢ trials) ≤ n * 2 ^ 50 := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul le_rfl (FixedTrial.card_trials_le hkeys)
  refine (avg_flag_exists2_le _ _ hpair).trans ?_
  have hS' : (#((univ : Finset (Fin n)) ×ˢ trials) : ℝ≥0∞) ≤ n * 2 ^ 50 := by exact_mod_cast hS
  rw [card_glab]
  calc (#((univ : Finset (Fin n)) ×ˢ trials) : ℝ≥0∞) * (n * 2 ^ 480 * ((2 : ℝ≥0∞) ^ 1087)⁻¹)
      ≤ (n * 2 ^ 50) * (n * 2 ^ 480 * ((2 : ℝ≥0∞) ^ 1087)⁻¹) := mul_le_mul' hS' le_rfl
    _ = (n : ℝ≥0∞) ^ 2 * (2 ^ 530 * ((2 : ℝ≥0∞) ^ (530 + 557))⁻¹) := by
        rw [show (530 + 557 : ℕ) = 1087 from rfl, show (530 : ℕ) = 50 + 480 from rfl, pow_add]
        generalize (2 : ℝ≥0∞) ^ 50 = a
        generalize (2 : ℝ≥0∞) ^ 480 = b
        ring
    _ = _ := by rw [two_pow_mul_inv]

end scheme

/-- **The global `DigK'` for either profile.** -/
theorem avg_digK'J_profile_le (p : Profile) (Pm : Fin n → @leanSphincs.PublicParameter p.params)
    (data : Fin n → @leanSphincs.Security.GraphView.PublicData p.params) (k : X → Z)
    {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (K0 : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (letI := p.params; DigK'J Pm data π k P root K0)) ≤
      (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 557)⁻¹ :=
  @avg_digK'J_le n p.params Pm data k P root hP hr K0
    (_root_.leanSphincs.QuantumGame.Qrom.Assembly.Commit.keyBound_profile_le p)

end leanSphincs.QuantumGame.Multi.Qrpm

end
