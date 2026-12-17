module

public import Proof.Qrpm.Multi.Switch

@[expose] public section

/-!
# The joint SHAKE switch

All `n` key expansions are switched at once on the one shared permutation, over the cells
`Fin n × Edge` (`M_n = n · |Edge|`). User `i`'s cells are the scalar SHAKE edges of its own seed
(`shakeJoint`). Fits are coordinatewise (`shakeJoint_unique`, `shakeJoint_agree`).

* **Collision.** A first absorb carries its seed in bytes `[42, 74)`, so equal first absorbs of
  two users mean equal seeds (`absorbs_seed`); a first absorb has zero capacity, so it is never a
  squeezed output of an injective table without zero-capacity outputs. Hence the joint source is
  injective for distinct seeds (`shakeJoint_injective`), and the bad probability is at most
  `C(n, 2)/2^256 + M_n²/2^1600 + M_n/2^512` (`shake_collision_joint`).
* **Support.** For fixed exposed rates and reference permutation, a fixed basis query moves only
  if it guesses one user's seed through that user's public key word (`n / 2^256` by a union
  over users) or one of the `M_n` hidden 512-bit capacities, as an input or as an output
  (`shake_support_joint`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Qrpm (Permutation Histories UniqueFit Fits Good force Absorbs Rate Cap Edge
  rateEquiv shakeSource shake_unique shake_agree shakeSource_hit shakeSource_injective
  exists_absorbed firstShake_inj cap_firstShake zeroCap avg_collision avg_zeroCap card_state
  card_seed card_cap avg_coord avg_flag_unique avg_hidden_hit basis_moved force_confined
  inPoint outPoint project reassemble visibleP visibleP_fillRate keyP keyK streams extracted
  histories flag_le_one)
open scoped ENNReal

variable {n P : ℕ}

/-- The row of user `i` of a table on cells. -/
def row {E α : Type} (v : Fin n × E → α) (i : Fin n) : E → α := fun e ↦ v (i, e)

/-- Every user's SHAKE sources, each computed from that user's seed and row only. -/
def shakeJoint (p : Profile) (z : Fin n → Seed) (v : Fin n × Edge → KeccakState) :
    Fin n × Edge → KeccakState :=
  fun j ↦ shakeSource p (z j.1) (row v j.1) j.2

/-- The honest vector extracted from the exposed rates. -/
def extractedN (p : Profile) (r : Fin n × Edge → Rate) (π : Permutation) : Honest n :=
  fun i ↦ extracted p (row r i) π

/-- The honest vector of the original game. -/
def originalN (p : Profile) (z : Fin n → Seed) (π : Permutation) : Honest n :=
  fun i ↦ rpmHonest p (z i) π

noncomputable def cells (n : ℕ) : ℝ≥0∞ := n * QuantumGame.Qrpm.M

noncomputable def shakeHitN (n : ℕ) : ℝ≥0∞ := n * (2^256)⁻¹ + 2 * cells n * (2^512)⁻¹

noncomputable def shakeBadN (n : ℕ) : ℝ≥0∞ :=
  n.choose 2 * (2^256)⁻¹ + (cells n ^ 2 * (2^1600)⁻¹ + cells n * (2^512)⁻¹)

theorem card_cells : (Fintype.card (Fin n × Edge) : ℝ≥0∞) = cells n := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rfl

theorem fits_row {p : Profile} {z : Fin n → Seed} {v : Fin n × Edge → KeccakState}
    {π : Permutation} (h : QuantumGame.Qrpm.Fits (shakeJoint p z v) v π) (i : Fin n) :
    QuantumGame.Qrpm.Fits (shakeSource p (z i) (row v i)) (row v i) π :=
  fun e ↦ h (i, e)

theorem shakeJoint_unique (p : Profile) (z : Fin n → Seed) : UniqueFit (shakeJoint p z) := by
  intro v w π hv hw
  funext j
  exact congrFun (shake_unique p (z j.1) _ _ π (fits_row hv j.1) (fits_row hw j.1)) j.2

theorem shakeJoint_agree (p : Profile) (z : Fin n → Seed) (v : Fin n × Edge → KeccakState)
    (π : Permutation) (h : QuantumGame.Qrpm.Fits (shakeJoint p z v) v π) :
    originalN p z π = extractedN p (project rateEquiv v) π :=
  funext fun i ↦ shake_agree p (z i) (row v i) π (fits_row h i)

/-! ## Collision -/

/-- First absorbs of two seeds, under any key words, coincide only for equal seeds. -/
theorem absorbs_seed {p : Profile} {s s' : Seed} {w w' : Word} {x : KeccakState}
    (h : Absorbs p s w x) (h' : Absorbs p s' w' x) : s = s' := by
  obtain ⟨y, hy, ey, fy⟩ := exists_absorbed h
  obtain ⟨y', hy', ey', fy'⟩ := exists_absorbed h'
  rw [firstShake_inj hy hy' (fy.trans fy'.symm), ey'] at ey
  exact Vector.toList_inj.mp ey.symm

theorem shakeJoint_injective (p : Profile) {z : Fin n → Seed} (hz : Function.Injective z)
    {v : Fin n × Edge → KeccakState} (hv : Function.Injective v)
    (h0 : ∀ j, ¬(rateEquiv (v j)).2 = zeroCap) : Function.Injective (shakeJoint p z v) := by
  have user (a b : Fin n × Edge) (h : shakeJoint p z v a = shakeJoint p z v b) : a.1 = b.1 := by
    have h1 := shakeSource_hit (p := p) (s := z a.1) (v := row v a.1) ⟨a.2, rfl⟩
    have h2 := shakeSource_hit (p := p) (s := z b.1) (v := row v b.1) ⟨b.2, h.symm⟩
    have cap {s : Seed} {w : Word} {j : Fin n × Edge} (ha : Absorbs p s w (v j)) : False := by
      obtain ⟨y, -, -, fy⟩ := exists_absorbed ha
      exact h0 j (by rw [← fy]; exact cap_firstShake y)
    rcases h1 with h1 | ⟨d, hd⟩ <;> rcases h2 with h2 | ⟨d', hd'⟩
    · exact hz (absorbs_seed h1 h2)
    · exact (cap (j := (b.1, d')) (by
        rw [show v (b.1, d') = shakeSource p (z a.1) (row v a.1) a.2 from hd']; exact h1)).elim
    · exact (cap (j := (a.1, d)) (by
        rw [show v (a.1, d) = shakeJoint p z v a from hd]; exact h2)).elim
    · exact (Prod.mk.inj (@hv (a.1, d) (b.1, d') (hd.trans hd'.symm))).1
  rintro ⟨i, e⟩ ⟨i', e'⟩ h
  obtain rfl : i = i' := user _ _ h
  have hr : Function.Injective (row v i) := fun d d' hd ↦ congrArg Prod.snd (hv hd)
  exact congrArg (Prod.mk i) (shakeSource_injective p (z i) hr (fun d ↦ h0 (i, d)) h)

theorem shake_collision_joint (p : Profile) :
    avg (fun z : Fin n → Seed ↦ avg fun v : Fin n × Edge → KeccakState ↦
      flag (¬Good (shakeJoint p z v) v)) ≤ shakeBadN n := by
  have point (z : Fin n → Seed) : (avg fun v : Fin n × Edge → KeccakState ↦
      flag (¬Good (shakeJoint p z v) v)) ≤
        flag (¬Function.Injective z) + (cells n ^ 2 * (2^1600)⁻¹ + cells n * (2^512)⁻¹) := by
    by_cases hz : Function.Injective z
    · rw [flag_false (not_not.2 hz), zero_add]
      have h := avg_collision (shakeJoint p z) (fun x ↦ (rateEquiv x).2 = zeroCap)
        fun _ hv h0 ↦ shakeJoint_injective p hz hv h0
      rwa [avg_zeroCap, card_state, card_cells, Nat.cast_pow, Nat.cast_ofNat] at h
    · rw [flag_true hz]
      exact (avg_le fun _ ↦ flag_le_one _).trans le_self_add
  refine (avg_mono point).trans ?_
  rw [avg_add, avg_const, shakeBadN]
  refine add_le_add ((avg_not_injective_pairs n).trans_eq ?_) le_rfl
  rw [card_seed]

/-! ## Support -/

theorem shake_support_joint (p : Profile) (r : Fin n × Edge → Rate) (π : Permutation)
    (t : BasisQuery) :
    avg (fun θ : (Fin n → Seed) × (Fin n × Edge → Cap) ↦ flag (basisAnswer π t ≠
      basisAnswer (swapAt rateEquiv (shakeJoint p) r π θ) t)) ≤ shakeHitN n := by
  classical
  let Pk (i : Fin n) : Word := keyP (r (i, none))
  let L := (Finset.univ : Finset (Fin n)).toList
  have step := avg_mono (g := fun θ : (Fin n → Seed) × (Fin n × Edge → Cap) ↦
      flag ((∃ i ∈ L, Absorbs p (θ.1 i) (Pk i) (inPoint π t)) ∨
        (∃ j, reassemble rateEquiv r θ.2 j = inPoint π t) ∨
        ∃ j, reassemble rateEquiv r θ.2 j = outPoint π t))
    fun θ ↦ flag_mono fun h ↦ by
      rcases basis_moved force_confined (shakeJoint p θ.1 (reassemble rateEquiv r θ.2))
        (reassemble rateEquiv r θ.2) π t h with ⟨⟨i, e⟩, hj⟩ | hj
      · rcases shakeSource_hit (p := p) (s := θ.1 i)
          (v := row (reassemble rateEquiv r θ.2) i) ⟨e, hj⟩ with ha | ⟨d, hd⟩
        · have hP : visibleP (row (reassemble rateEquiv r θ.2) i) = Pk i :=
            visibleP_fillRate (row r i) (row θ.2 i)
          rw [hP] at ha
          exact Or.inl ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ha⟩
        · exact Or.inr (Or.inl ⟨(i, d), hd⟩)
      · exact Or.inr (Or.inr hj)
  have hs : avg (fun θ : (Fin n → Seed) × (Fin n × Edge → Cap) ↦
      flag (∃ i ∈ L, Absorbs p (θ.1 i) (Pk i) (inPoint π t))) ≤ n * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    have h := avg_flag_list L (fun i (θ : (Fin n → Seed) × (Fin n × Edge → Cap)) ↦
        Absorbs p (θ.1 i) (Pk i) (inPoint π t)) fun i ↦ by
      rw [avg_prod]
      simp only [avg_const]
      rw [avg_coord i fun s ↦ flag (Absorbs p s (Pk i) (inPoint π t))]
      exact (avg_flag_unique fun _ _ ↦ absorbs_seed).trans_eq (by rw [card_seed])
    rwa [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h
  have hv (x : KeccakState) : avg (fun θ : (Fin n → Seed) × (Fin n × Edge → Cap) ↦
      flag (∃ j, reassemble rateEquiv r θ.2 j = x)) ≤ cells n * (2 ^ 512 : ℝ≥0∞)⁻¹ :=
    (avg_hidden_hit (fun j (c : Cap) ↦ rateEquiv.symm (r j, c))
      (fun j _ _ h ↦ congrArg Prod.snd (rateEquiv.symm.injective h)) x).trans_eq
      (by rw [card_cells, card_cap])
  refine step.trans (avg_flag_union.trans (add_le_add hs (avg_flag_union.trans
    (add_le_add (hv _) (hv _))))) |>.trans_eq ?_
  rw [shakeHitN, two_mul, add_mul]

/-- Reference histories of every user of the extracted vector. -/
noncomputable def extractedHistories (p : Profile) (r : Fin n × Edge → Rate) (π : Permutation)
    (i : Fin n) : Histories π fun σ ↦ extractedN p r σ i :=
  histories p (keyP (r (i, none))) (keyK (r (i, none))) (streams (row r i)) none π

/-- **The SHAKE hop.** All `n` expansions switch at once; the PRF keys stay private. -/
theorem shake_hop (p : Profile) {a : Adversary n P Parallel.Rpm} {q t s : ℕ}
    (ha : Bounded a q t s) :
    (avg fun z ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (originalN p z π) a) ^
        (2⁻¹ : ℝ) ≤
      (avg fun r ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (extractedN p r π) a) ^
          (2⁻¹ : ℝ) + cost n P q t (shakeHitN n) + shakeBadN n ^ (2⁻¹ : ℝ) :=
  reprogram rateEquiv (shakeJoint p) (originalN p) (extractedN p) ha (shakeJoint_unique p)
    (shakeJoint_agree p) (shake_collision_joint p) (shake_support_joint p)
    (extractedHistories p)

end leanSphincs.QuantumGame.Multi.Qrpm
