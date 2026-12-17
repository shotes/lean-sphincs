module

public import Proof.Qrpm.Multi.Shake
public import Proof.Quantum.Multi.Products

@[expose] public section

/-!
# The joint PRF switch

For a fixed vector of public key words `A` and tables `T`, all `n · 2^320` one-block PRF inputs
`k_i ‖ A_i ‖ FRAME ‖ msg` are switched at once over the cells `Fin n × Req` (`N_n = n · 2^320`).
The secret key occupies `[0, 32)`. The cells are an injection exactly when `A` is: a first block
determines `A_i` at `[32, 52)`
and the message, hence the user (`prfJoint_injective`). This uses only `Function.Injective A`,
never distinct PRF keys; every statement below carries `Function.Injective A` as a premise.

* **Collision.** Only a collision of the uniform outputs: `N_n² / 2^1600` (`prf_collision_joint`).
* **Support.** A fixed input names at most one user before it guesses that user's secret key,
  `2^-256`, or it hits one of the `N_n` hidden 1440-bit tails as an output: `N_n / 2^1440`
  (`prf_support_joint`). Only the 160-bit heads are exposed.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Qrpm (Permutation Histories UniqueFit Fits Good force Tail headEquiv firstPrf
  prf_agree avg_not_injective card_req card_seed card_tail avg_coord avg_flag_point
  avg_hidden_hit basis_moved force_confined inPoint outPoint project reassemble publicH
  histories)
open scoped ENNReal

variable {n P : ℕ}

/-- Every user's PRF inputs. They depend neither on the assignment nor on the tables. -/
def prfJoint (A : Fin n → Word) (k : Fin n → Seed) (_ : Fin n × Req → KeccakState) :
    Fin n × Req → KeccakState :=
  fun j ↦ firstPrf (A j.1) (k j.1) j.2

/-- The honest vector after the SHAKE hop: tagged key words, private PRF keys. -/
def middleN (p : Profile) (A : Fin n → Word) (k : Fin n → Seed) (T : Fin n → Table)
    (π : Permutation) : Honest n :=
  fun i ↦ middle p (publicH π) (A i) (k i) (T i)

/-- The detached honest vector: private bases `R i` for each user. -/
def detachedN (p : Profile) (A : Fin n → Word) (T : Fin n → Table) (R : Fin n → Bases)
    (π : Permutation) : Honest n :=
  fun i ↦ detached p (publicH π) (A i) (T i) (R i)

noncomputable def requests (n : ℕ) : ℝ≥0∞ := n * 2^320

noncomputable def prfHitN (n : ℕ) : ℝ≥0∞ := (2^256)⁻¹ + requests n * (2^1440)⁻¹

noncomputable def prfBadN (n : ℕ) : ℝ≥0∞ := requests n ^ 2 * (2^1600)⁻¹

theorem card_requests : (Fintype.card (Fin n × Req) : ℝ≥0∞) = requests n := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, card_req]
  rfl

/-- A first PRF block fixes the key, the key word and the message. -/
theorem firstPrf_eq {w w' : Word} {k k' : Seed} {m m' : Req}
    (h : firstPrf w k m = firstPrf w' k' m') : k = k' ∧ w = w' ∧ m = m' := by
  have e := QuantumBridge.absorbOne_inj (by rw [length_prfInput]; omega)
    (by rw [length_prfInput]; omega) h
  unfold prfInput at e
  obtain ⟨e1, em⟩ := List.append_inj e (by simp [FRAME])
  obtain ⟨e2, -⟩ := List.append_inj e1 (by simp)
  obtain ⟨ek, ew⟩ := List.append_inj e2 (by simp)
  exact ⟨Vector.toList_inj.mp ek, Vector.toList_inj.mp ew, Vector.toList_inj.mp em⟩

theorem prfJoint_injective {A : Fin n → Word} (hA : Function.Injective A) (k : Fin n → Seed)
    (v : Fin n × Req → KeccakState) : Function.Injective (prfJoint A k v) := by
  rintro ⟨i, m⟩ ⟨i', m'⟩ h
  obtain ⟨-, ew, em⟩ := firstPrf_eq h
  obtain rfl := hA ew
  exact Prod.ext rfl em

theorem prfJoint_unique (A : Fin n → Word) (k : Fin n → Seed) : UniqueFit (prfJoint A k) := by
  intro v w π hv hw
  funext j
  rw [← hv j, ← hw j]
  rfl

theorem prfJoint_agree (p : Profile) (A : Fin n → Word) (T : Fin n → Table) (k : Fin n → Seed)
    (v : Fin n × Req → KeccakState) (π : Permutation)
    (h : QuantumGame.Qrpm.Fits (prfJoint A k v) v π) :
    middleN p A k T π = detachedN p A T (Function.curry (project headEquiv v)) π :=
  funext fun i ↦ prf_agree p (A i) (T i) (k i) (row v i) π fun m ↦ h (i, m)

theorem prf_collision_joint {A : Fin n → Word} (hA : Function.Injective A) (k : Fin n → Seed) :
    avg (fun v : Fin n × Req → KeccakState ↦ flag (¬Good (prfJoint A k v) v)) ≤ prfBadN n := by
  refine (avg_mono (g := fun v : Fin n × Req → KeccakState ↦ flag (¬Function.Injective v))
    fun v ↦ flag_mono fun hn hv ↦ hn ⟨prfJoint_injective hA k v, hv⟩).trans
    (avg_not_injective.trans_eq ?_)
  rw [card_requests, QuantumGame.Qrpm.card_state, Nat.cast_pow, Nat.cast_ofNat, prfBadN]

/-- The key-guessing part of the support: a fixed state is the first block of at most one
user, whose key it then fixes. -/
theorem avg_prf_input {A : Fin n → Word} (hA : Function.Injective A) (x : KeccakState) :
    avg (fun θ : (Fin n → Seed) × (Fin n × Req → Tail) ↦
      flag (∃ j : Fin n × Req, firstPrf (A j.1) (θ.1 j.1) j.2 = x)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ (i : Fin n) (s : Seed) (m : Req), firstPrf (A i) s m = x
  · obtain ⟨i₀, s₀, m₀, h₀⟩ := hx
    refine (avg_mono (g := fun θ : (Fin n → Seed) × (Fin n × Req → Tail) ↦ flag (θ.1 i₀ = s₀))
      fun θ ↦ flag_mono fun ⟨⟨i, m⟩, h⟩ ↦ ?_).trans_eq ?_
    · rw [avg_prod]
      simp only [avg_const]
      rw [avg_coord i₀ fun s ↦ flag (s = s₀), avg_flag_point, card_seed]
    · obtain ⟨ek, ew, -⟩ := firstPrf_eq (h.trans h₀.symm)
      obtain rfl := hA ew
      exact ek
  · refine avg_le fun θ ↦ ?_
    rw [flag_false fun ⟨j, h⟩ ↦ hx ⟨j.1, θ.1 j.1, j.2, h⟩]
    exact zero_le

theorem prf_support_joint {A : Fin n → Word} (hA : Function.Injective A)
    (r : Fin n × Req → Word) (π : Permutation) (t : BasisQuery) :
    avg (fun θ : (Fin n → Seed) × (Fin n × Req → Tail) ↦ flag (basisAnswer π t ≠
      basisAnswer (swapAt headEquiv (prfJoint A) r π θ) t)) ≤ prfHitN n := by
  have step := avg_mono (g := fun θ : (Fin n → Seed) × (Fin n × Req → Tail) ↦
      flag ((∃ j : Fin n × Req, firstPrf (A j.1) (θ.1 j.1) j.2 = inPoint π t) ∨
        ∃ j, reassemble headEquiv r θ.2 j = outPoint π t))
    fun θ ↦ flag_mono fun h ↦ basis_moved force_confined
      (prfJoint A θ.1 (reassemble headEquiv r θ.2)) (reassemble headEquiv r θ.2) π t h
  have hv : avg (fun θ : (Fin n → Seed) × (Fin n × Req → Tail) ↦
      flag (∃ j, reassemble headEquiv r θ.2 j = outPoint π t)) ≤
        requests n * (2 ^ 1440 : ℝ≥0∞)⁻¹ :=
    (avg_hidden_hit (fun j (c : Tail) ↦ headEquiv.symm (r j, c))
      (fun j _ _ h ↦ congrArg Prod.snd (headEquiv.symm.injective h)) _).trans_eq
      (by rw [card_requests, card_tail])
  exact step.trans (avg_flag_union.trans (add_le_add (avg_prf_input hA _) hv))

/-- Reference histories of every user of the detached vector. -/
noncomputable def detachedHistories (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (r : Fin n × Req → Word) (π : Permutation) (i : Fin n) :
    Histories π fun σ ↦ detachedN p A T (Function.curry r) σ i :=
  histories p (A i) zeros (T i) (some (row r i)) π

/-- **The PRF hop** for injective key words: the PRF keys become private uniform heads. -/
theorem prf_hop (p : Profile) {A : Fin n → Word} (hA : Function.Injective A) (T : Fin n → Table)
    {a : Adversary n P Parallel.Rpm} {q t s : ℕ} (ha : Bounded a q t s) :
    (avg fun k ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (middleN p A k T π) a) ^
        (2⁻¹ : ℝ) ≤
      (avg fun R ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (detachedN p A T R π) a) ^
          (2⁻¹ : ℝ) + cost n P q t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ) := by
  have h := reprogram headEquiv (prfJoint A) (middleN p A · T)
    (fun r π ↦ detachedN p A T (Function.curry r) π) ha (prfJoint_unique A)
    (prfJoint_agree p A T) ((avg_le fun k ↦ prf_collision_joint hA k))
    (prf_support_joint hA) (detachedHistories p A T)
  rwa [avg_curry (fun R : Fin n → Bases ↦ avg fun π ↦
    winOf (Parallel.oracle P (rpmAction π)) (detachedN p A T R π) a)] at h

end leanSphincs.QuantumGame.Multi.Qrpm
