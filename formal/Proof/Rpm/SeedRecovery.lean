module

public import Proof.Transfer.SeedRecovery
public import Proof.Rpm.Bridge
public import Proof.Rpm.Cost
public import Proof.SeedGame.Bound

@[expose] public section

/-!
# Seed-recovery resistance of the proofs' scheme in the random-permutation model

Instantiates `SchemeWithTwoHashes` for the seed-recovery game (`seedRecoveryScheme`), equates its
ROM experiment to `SeedGame.experiment` (`romExperiment_seedRecovery_eq`), and transfers the ROM
bound (`SeedGame.seedAdvantage_le_seedFree`, `SeedGame.probEvent_seedFree_le`) to the random-
permutation model via `Transfer.rpm_bound` (`plainSeedRecoveryGame_rpm_le`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-! ## The seed-recovery scheme with two hashes -/

/-- leanSPHINCS in the seed-recovery game with the two hash oracles: the verifier re-derives the
public key from the candidate seed and compares it with `pk`; any signing transcript wins. -/
noncomputable def seedRecoveryScheme :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed PublicKey Seeded.SecretKey
      Message (Option Signature) MasterSeed where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp SchemeHashSpec _)
  verify pk candidate := do
    let (derivedKey, _) ← (Seeded.keygenFromSeed candidate : OracleComp SchemeHashSpec _)
    return decide (derivedKey = pk)
  win _ _ := true

/-- `seedRecoveryScheme` with its two hashes computed over `π`. -/
noncomputable abbrev seedRecoverySchemeOverPermutation :
    SchemeWithWin MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) MasterSeed :=
  seedRecoveryScheme.overPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

/-- `rpmScheme.seedRecoveryWithWin` is `seedRecoveryScheme` with its two hashes over `π`. -/
theorem rpmScheme_seedRecoveryWithWin :
    rpmScheme.seedRecoveryWithWin = seedRecoverySchemeOverPermutation := by
  unfold SignatureScheme.seedRecoveryWithWin seedRecoverySchemeOverPermutation
    SchemeWithTwoHashes.overPermutation seedRecoveryScheme
  congr 1
  · funext seed
    exact rpmScheme_generateKeys seed
  · funext secretKey message
    exact rpmScheme_sign secretKey message
  · funext pk candidate
    simp only [simulateQ_bind, simulateQ_pure]
    rw [rpmScheme_generateKeys candidate]
    rfl

/-! ## Equivalence of the ROM game with `SeedGame` -/

/-- Dropping the unused signing log from the ROM phase of `seedRecoveryScheme` yields
`SeedGame.oracles`. -/
theorem fst_map_seedRecovery_romPhase (sk : Seeded.SecretKey) {α : Type}
    (oa : OracleComp (HashWorld + SigningSpec) α) :
    Prod.fst <$> (simulateQ (QueryImpl.ofLift HashWorld
        (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
        Transfer.signingOracle shakePrefix seedRecoveryScheme sk) oa).run =
      simulateQ (SeedGame.oracles sk) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | m
    · have hlift : (liftM (HashWorld.query t) :
          WriterT (QueryLog SigningSpec) (OracleComp HashWorld) _).run =
          (fun u ↦ (u, [])) <$> (liftM (HashWorld.query t) : OracleComp HashWorld _) := rfl
      have hrhs : simulateQ (SeedGame.oracles sk)
            (liftM ((HashWorld + SigningSpec).query (.inl t)) >>= k) =
          liftM (HashWorld.query t) >>= fun u ↦ simulateQ (SeedGame.oracles sk) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hrhs]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, WriterT.run_bind', hlift,
        bind_map_left, map_bind]
      refine bind_congr fun u ↦ ?_
      simpa [Functor.map_map] using ih u
    · have hsign : (Transfer.signingOracle shakePrefix seedRecoveryScheme sk m).run =
          (fun u ↦ (u, [(⟨m, u⟩ : (_ : Message) × Option Signature)])) <$>
            (liftM (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) :
              OracleComp HashWorld (Option Signature)) := by
        simp [Transfer.signingOracle, seedRecoveryScheme, simulateQ_hashW_sign]
      have hrhs : simulateQ (SeedGame.oracles sk)
            (liftM ((HashWorld + SigningSpec).query (.inr m)) >>= k) =
          (liftM (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) :
              OracleComp HashWorld (Option Signature)) >>= fun u ↦
            simulateQ (SeedGame.oracles sk) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hrhs]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inr, WriterT.run_bind', hsign, bind_map_left, map_bind]
      refine bind_congr fun u ↦ ?_
      simpa [Functor.map_map] using ih u

/-- The transfer's ROM game for `seedRecoveryScheme` is `SeedGame.game`. -/
theorem romGame_seedRecovery_eq
    (main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed) :
    romGame shakePrefix seedRecoveryScheme main = SeedGame.game ⟨main⟩ := by
  unfold romGame SeedGame.game
  simp only [seedRecoveryScheme, simulateQ_hashW_keygen, simulateQ_bind, simulateQ_pure,
    Bool.true_and, bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  rw [← fst_map_seedRecovery_romPhase sk (main pk), bind_map_left]
  rfl

/-- The transfer's ROM experiment for `seedRecoveryScheme` is `SeedGame.experiment`. -/
theorem romExperiment_seedRecovery_eq
    (main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed) :
    romExperiment shakePrefix seedRecoveryScheme main = SeedGame.experiment ⟨main⟩ := by
  unfold romExperiment SeedGame.experiment
  rw [← countedOracle_eq, romGame_seedRecovery_eq]

/-! ## Tight ROM bound for 160-bit digests and transfer to the RPM -/

/-- In the ROM, for 160-bit digests (`maxLayerHeight = 20`, `chainLength = 16`), any adversary
whose experiment makes at most `Q` hash calls wins with probability at most
`(2 · 2^64 + 37) · Q / 2^320`. -/
theorem seedGame_advantage_160 (hD : digestBits = 160) (hH : maxLayerHeight = 20)
    (hW : chainLength = 16) (Q : ℕ) (adv : SeedGame.Adversary)
    (hbound : SeedGame.QueryBound adv Q) :
    SeedGame.advantage adv ≤ ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 := by
  have heps : SeedGame.Collision.eps * SeedGame.Collision.eps = ((2 : ℝ≥0∞) ^ 320)⁻¹ := by
    rw [SeedGame.Collision.eps, hD, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add, ← ENNReal.inv_pow]
  have hcount : ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) = 37 := by
    rw [hH, hW]
    norm_num
  have hfree := (SeedGame.probEvent_seedFree_le adv Q).trans (le_of_eq (show
      (Q : ℝ≥0∞) * SeedGame.Collision.eps *
          (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * SeedGame.Collision.eps) =
        (37 : ℝ≥0∞) * Q / 2 ^ 320 by
    rw [hcount, div_eq_mul_inv, ← heps]
    ring))
  have h256 : (2 : ℝ≥0∞) * ((Q : ℝ≥0∞) / 2 ^ 256) = ((2 * 2 ^ 64 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 := by
    have hcancel : (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 64 = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    simp only [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (320 : ℕ) = 64 + 256 from rfl, pow_add]
    calc (2 : ℝ≥0∞) * ((Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256)
        = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 64) *
            (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by rw [hcancel, mul_one]; ring
      _ = 2 * 2 ^ 64 * (Q : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256) := by ring
  refine (SeedGame.seedAdvantage_le_seedFree adv Q hbound).trans ?_
  refine (add_le_add hfree (le_of_eq h256)).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- In the RPM, an adversary in `plainSeedRecoveryGame rpmScheme` making at most `b₁` direct
permutation calls and `b₂` signing requests on every path wins with probability at most
`(2 · 2^64 + 37) · Q / 2^320 + Q² / 2^509`, where `Q = 2 · keygenCost + b₁ + signCost · b₂`. -/
theorem plainSeedRecoveryGame_rpm_le (hD : digestBits = 160) (hH : maxLayerHeight = 20)
    (hW : chainLength = 16)
    (main : PublicKey → OracleComp (RandomPermutationOracles + SigningSpec) MasterSeed)
    (b₁ b₂ : ℕ)
    (h1 : ∀ pk, QueryCostAtMost (main pk) ownCalls b₁)
    (h2 : ∀ pk, QueryCostAtMost (main pk) signingRequests b₂) :
    Pr{let b ← runWithRandomPermutation (plainSeedRecoveryGame rpmScheme main)}[b = true] ≤
      ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) *
          (Cost.keygenCost + (b₁ + Cost.signCost * b₂) + Cost.keygenCost : ℕ) / 2 ^ 320 +
        ((Cost.keygenCost + (b₁ + Cost.signCost * b₂) + Cost.keygenCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  rw [plainSeedRecoveryGame_eq_withWin, rpmScheme_seedRecoveryWithWin]
  have hK : ∀ seed, QueryCostAtMost (seedRecoverySchemeOverPermutation.generateKeys seed)
      permutationCallCost Cost.keygenCost := fun seed ↦ by
    change QueryCostAtMost (schemeOverPermutation.generateKeys seed)
      permutationCallCost Cost.keygenCost
    rw [← rpmScheme_generateKeys]
    exact Cost.rpm_keygen_cost seed
  have hs : ∀ sk m, QueryCostAtMost (seedRecoverySchemeOverPermutation.sign sk m)
      permutationCallCost Cost.signCost := fun sk m ↦ by
    change QueryCostAtMost (schemeOverPermutation.sign sk m)
      permutationCallCost Cost.signCost
    rw [← rpmScheme_sign]
    exact Cost.rpm_sign_cost sk m
  have hV : ∀ pk cand, QueryCostAtMost (seedRecoverySchemeOverPermutation.verify pk cand)
      permutationCallCost Cost.keygenCost := fun pk cand ↦ by
    show QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (seedRecoveryScheme.verify pk cand))
      permutationCallCost Cost.keygenCost
    simp only [seedRecoveryScheme, simulateQ_bind, simulateQ_pure]
    have hk : QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (Seeded.keygenFromSeed cand : OracleComp SchemeHashSpec _))
        permutationCallCost Cost.keygenCost := hK cand
    exact (hk.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.add_zero _).le
  have hQ := forgeryGameWithWin_cost seedRecoverySchemeOverPermutation main hK hs hV h1 h2
  refine rpm_bound keccakReading shakeXofReading seedRecoveryScheme
    (fun q ↦ ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * q / 2 ^ 320) (fun q m hm ↦ ?_) main _ hQ
  -- `hm` mentions `shakeXofReading.cut`; restate it with `shakePrefix` so that the kernel never
  -- has to unfold `romExperiment` to compare the two (it diverges when it can see the body of
  -- `SampleableType.ofFintype`, as `lake check` does).
  have hcut : shakeXofReading.cut = shakePrefix := rfl
  rw [hcut] at hm
  have hbound : SeedGame.QueryBound ⟨m⟩ q := fun r hr ↦ by
    rw [← romExperiment_seedRecovery_eq] at hr
    exact hm r hr
  have hres := seedGame_advantage_160 hD hH hW q ⟨m⟩ hbound
  rw [SeedGame.advantage, ← romExperiment_seedRecovery_eq] at hres
  exact hres

end leanSphincs.Rpm

end
