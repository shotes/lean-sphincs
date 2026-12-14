module

public import Proof.Signing.Defs
public import Proof.Scheme.Landing
public import Proof.Scheme.LandedDigest

@[expose] public section

/-! The signer's two searches as `search`, and the share of answers each rejects. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-! ### The randomizer search -/

/-- The randomizer search from the randomizer `R + t` is the search from `t`. -/
theorem signDigestLoop_eq_search_from (sk : Seeded.SecretKey) (m : Message) (R : Randomness) :
    ∀ N t : ℕ, (Seeded.signDigestLoop sk m N (R + BitVec.ofNat digestBits t) :
        OracleComp TwoHash (Option (Randomness × Index))) =
      search (digestInputs sk m R) landDecode
        (fun t index ↦ pure (R + BitVec.ofNat digestBits t, index)) N t
  | 0, _ => rfl
  | N + 1, t => by
      rw [Seeded.signDigestLoop, search, Seeded.signAttempt, Concrete.messageDigestCall]
      simp only [bind_assoc]
      refine bind_congr fun u ↦ ?_
      have hnext : R + BitVec.ofNat digestBits t + 1 = R + BitVec.ofNat digestBits (t + 1) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      by_cases h : Landed (Concrete.blockIndex u)
      · simp [landDecode, h]
      · simp only [landDecode, h, ite_false, pure_bind]
        rw [hnext]
        exact signDigestLoop_eq_search_from sk m R N (t + 1)

theorem signDigestLoop_eq_search (sk : Seeded.SecretKey) (m : Message) (N : ℕ) (R : Randomness) :
    (Seeded.signDigestLoop sk m N R : OracleComp TwoHash (Option (Randomness × Index))) =
      search (digestInputs sk m R) landDecode
        (fun t index ↦ pure (R + BitVec.ofNat digestBits t, index)) N 0 := by
  have h := signDigestLoop_eq_search_from sk m R N 0
  rwa [show R + BitVec.ofNat digestBits 0 = R by simp] at h

/-- The digest calls that all answer `u`. -/
def constCalls (u : HashOutput) : DigestCall → HashOutput := fun _ ↦ u

theorem constCalls_bijective : Function.Bijective (constCalls : HashOutput → _) := by
  refine ⟨fun u v h ↦ congrFun h firstCall, fun f ↦ ⟨f firstCall, ?_⟩⟩
  funext call
  rw [Security.digestCall_eq_first call]
  rfl

/-- A uniform hash output selects a kept instance with probability `2^(r - h)`. -/
theorem probEvent_landed_blockIndex :
    Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[Landed (Concrete.blockIndex u)] =
      ((2 : ℝ≥0∞) ^ (totalHeight - subtreeHeight))⁻¹ := by
  have hcalls := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    constCalls_bijective).prEvent_eq
      (fun outputs : DigestCall → HashOutput ↦ Landed (Concrete.blockIndex (outputs firstCall)))
  have hdigest := Security.evalDist_digestBlock_uniform.prEvent_eq
    (fun digest : MessageDigest ↦ Landed (Concrete.digestIndex digest))
  simp only [prEvent_map] at hcalls hdigest
  have hland := Lifetime.probEvent_landed_localDigest (fun _ ↦ True)
  simp only [and_true] at hland
  rw [(SampleableType.prEvent_uniformSample_eq_one_iff (fun _ ↦ True)).mpr (fun _ ↦ trivial),
    mul_one, ← hdigest] at hland
  simp only [Concrete.digestIndex_truncate] at hland hcalls
  rw [← hcalls] at hland
  rw [show (fun u : HashOutput ↦ Landed (Concrete.blockIndex u)) =
    fun u ↦ Landed (Concrete.blockIndex (constCalls u firstCall)) from rfl]
  rw [hland, Nat.cast_pow, Nat.cast_ofNat]

theorem failMass_landDecode : Completeness.failMass landDecode ≤ landFail := by
  rw [Completeness.failMass_eq_probEvent, landFail, ← probEvent_landed_blockIndex,
    ← OracleComp.prEvent_not_eq_one_sub]
  refine le_of_eq (prEvent_congr _ _ _ fun u ↦ ?_)
  by_cases h : Landed (Concrete.blockIndex u) <;> simp [landDecode, h]

theorem digestInputs_mem (sk : Seeded.SecretKey) (m : Message) (R : Randomness) (t : ℕ) :
    digestInputs sk m R t ∈ digestClass :=
  ⟨_, _, _, _, rfl⟩

theorem digestInputs_inj (sk : Seeded.SecretKey) (m : Message) (R : Randomness) {s t : ℕ}
    (hs : s < 2 ^ 32) (ht : t < 2 ^ 32) (h : digestInputs sk m R s = digestInputs sk m R t) :
    s = t := by
  have hR := (Security.messageDigestInput_injective h).2.2.2
  have hpow : (2 : ℕ) ^ 32 ≤ 2 ^ digestBits :=
    Nat.pow_le_pow_right (by decide) (by rw [digestBits_eq]; decide)
  exact ofNat_inj_of_lt (lt_of_lt_of_le hs hpow) (lt_of_lt_of_le ht hpow)
    (add_left_cancel hR)

/-! ### The counter search -/

/-- The counter search from the counter `c` is the search from `c`. -/
theorem otsSignFrom_eq_search_from (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (msg : HashInput) :
    ∀ N c : ℕ, (Seeded.otsSignFrom P lay tree leaf seed msg N c :
      OracleComp TwoHash (Option (Counter × (ChainIndex → Digest)))) =
      search (Completeness.encodeInput P lay tree leaf msg) (fun u ↦ TargetSum.decodeOutput u)
        (otsOpen P lay tree leaf seed) N c
  | 0, _ => rfl
  | N + 1, c => by
      rw [Seeded.otsSignFrom, search, Concrete.encode]
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun u ↦ ?_
      cases TargetSum.decodeOutput u with
      | none => exact otsSignFrom_eq_search_from P lay tree leaf seed msg N (c + 1)
      | some encoding => simp [otsOpen]

theorem otsSignFrom_eq_search (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (msg : HashInput) (N : ℕ) :
    (Seeded.otsSignFrom P lay tree leaf seed msg N 0 :
      OracleComp TwoHash (Option (Counter × (ChainIndex → Digest)))) =
      search (Completeness.encodeInput P lay tree leaf msg) (fun u ↦ TargetSum.decodeOutput u)
        (otsOpen P lay tree leaf seed) N 0 :=
  otsSignFrom_eq_search_from P lay tree leaf seed msg N 0

set_option exponentiation.threshold 1024 in
/-- The code has exactly `codeWords` words. -/
theorem codeCount_eq_codeWords : Completeness.codeCount targetSum = codeWords := by
  rw [Completeness.codeCount_target, Nat.geomSum_eq (by decide)]
  rw [chainLength_eq, numChains_eq, targetSum_eq]
  decide

open Completeness TargetSum in
/-- At least `codeWords * 2^96` hash outputs decode. -/
theorem codeWords_mul_le_card_accepting :
    codeWords * 2 ^ 96 ≤ (Finset.univ.filter fun u : HashOutput ↦ (decodeOutput u).isSome).card := by
  have hbits : 256 - numChains * winternitzBits = 96 := by
    rw [numChains_eq, winternitzBits_eq]
  have hS : ((Finset.univ.filter fun x : Encoding ↦ TargetSum.sum x = targetSum) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card =
      codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  have hinj : ((Finset.univ.filter fun x : Encoding ↦ TargetSum.sum x = targetSum) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card ≤
      (Finset.univ.filter fun u : HashOutput ↦ (decodeOutput u).isSome).card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ outputOf p.1 p.2.val)
    · intro p hp
      have hvalid : Valid p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      simp [decodeOutput_outputOf p.1 hvalid p.2.isLt]
    · intro p _ q _ heq
      have heq' : outputOf p.1 p.2.val = outputOf q.1 q.2.val := heq
      have e1 := congrArg outputEncoding heq'
      rw [outputEncoding_outputOf _ p.2.isLt, outputEncoding_outputOf _ q.2.isLt] at e1
      have e2 := congrArg outputValue heq'
      rw [outputValue_outputOf _ p.2.isLt, outputValue_outputOf _ q.2.isLt, e1] at e2
      exact Prod.ext e1 (Fin.ext (Nat.add_left_cancel e2))
  rw [hS, codeCount_eq_codeWords, hbits] at hinj
  exact hinj

open Completeness TargetSum in
theorem failMass_decodeOutput :
    Completeness.failMass (fun u ↦ TargetSum.decodeOutput u) ≤ encodeFail := by
  obtain ⟨accepted, haccepted⟩ :
      ∃ n, (Finset.univ.filter fun u : HashOutput ↦ (decodeOutput u).isSome).card = n := ⟨_, rfl⟩
  have hnat : codeWords * 2 ^ 96 ≤ accepted := haccepted ▸ codeWords_mul_le_card_accepting
  have hcard : (Fintype.card HashOutput : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
    rw [show Fintype.card HashOutput = 2 ^ 256 by simp [hashOutputBits], Nat.cast_pow, Nat.cast_ofNat]
  have hcompl : Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeOutput u).isSome]
      + Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeOutput u).isSome = true]
      = 1 := by
    rw [OracleComp.prEvent_not_eq_one_sub]
    exact add_tsub_cancel_of_le (prEvent_le_one _)
  have hreject : Pr{let u ←
      ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeOutput u).isSome = true]
      = failMass (fun out ↦ decodeOutput out) := by
    rw [failMass_eq_probEvent]
    exact prEvent_congr _ _ _ fun u ↦ by cases decodeOutput u <;> simp
  rw [hreject, probEvent_accept, hcard, haccepted] at hcompl
  have hshare : (codeWords : ℝ≥0∞) / 2 ^ 160 ≤ (accepted : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 160 * 2 ^ 96 by rw [← pow_add],
      ← mul_assoc, ENNReal.div_mul_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    exact_mod_cast hnat
  have hfail : failMass (fun out ↦ decodeOutput out) = 1 - (accepted : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_of_le_of_eq le_self_add hcompl)) (by rw [add_comm]; exact hcompl)
  rw [hfail, encodeFail]
  exact tsub_le_tsub_left hshare 1

theorem encodeInput_mem (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (msg : HashInput) (hmsg : msg.length = hashBytes) (t : ℕ) :
    Completeness.encodeInput P lay tree leaf msg t ∈ encodingClass lay :=
  ⟨P, tree, leaf, msg, BitVec.ofNat counterBits t, hmsg, rfl⟩

theorem encodeInput_length (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (msg : HashInput) (hmsg : msg.length = hashBytes) (t : ℕ) :
    (Completeness.encodeInput P lay tree leaf msg t).length < 136 := by
  have hc : (bytesBE 4 (BitVec.ofNat counterBits t)).length = 4 := bytesBE_length 4 _
  rw [Completeness.encodeInput, Security.tweakableHashInput_length', List.length_append, hmsg, hc,
    hashBytes_eq]
  norm_num

theorem costAtMost_otsOpen (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (t : ℕ) (encoding : Encoding) :
    CostAtMost (otsOpen P lay tree leaf seed t encoding) otsKeyCost := by
  unfold otsOpen
  refine (CostAtMost.otsSecrets _ _ _ _ _).bind (b := chainsCost) (fun _ ↦
    (CostAtMost.sequenceFin_const _ ((chainLength - 1) * chainStepCost) fun chainIdx ↦
      (CostAtMost.chainWalk _ _ _ _ _ _ _ _).mono
        (Nat.mul_le_mul_right _ (by have := (encoding chainIdx).isLt; omega))).bind
      (fun _ ↦ CostAtMost.pure _ 0) (by simp [chainsCost])) ?_
  simp only [otsKeyCost]
  omega

theorem costAtMost_keyMessage (P : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) :
    CostAtMost (Seeded.keyMessage P seed lay tree leaf : OracleComp TwoHash HashInput)
      (keyMessageCost lay) := by
  unfold Seeded.keyMessage
  split
  · next hbelow =>
    exact (CostAtMost.treeRoot _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
      (by simp [keyMessageCost, hbelow])
  · next hbelow =>
    exact (CostAtMost.forsKey _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
      (by simp [keyMessageCost, hbelow])

end leanSphincs.Signing
