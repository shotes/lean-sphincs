module

public import Proof.Spec.BridgeSign
public import Proof.Spec.BridgeVerify
public import Proof.Spec.Counted
public import Proof.Signing.Searches
public import Proof.Signing.Costed
public import Proof.Signing.Classes
public import Proof.Scheme.Pruning

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! With fixed hashes, a successful proofs' signer makes at least the spec signer's search attempts. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model Rpm Concrete Seeded

/-- The proofs' signer with fixed hash functions, with the number of its search queries. -/
noncomputable def oldSearches [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (sk : Seeded.SecretKey) (m : Message) : Option Signature × ℕ :=
  Id.run (simulateQ (Rpm.fixedHashes f T) (withQueryCost Signing.searchWeight
    (Seeded.sign sk m : OracleComp TwoHash (Option Signature))))

theorem tries_encodingLimit : encodingAttemptLimit = ATTEMPTS := rfl

theorem tries_digestLimit : digestAttemptLimit = ATTEMPTS := rfl

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit ATTEMPTS

/-! ### Values and counts under fixed hashes -/

section Count

variable [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)

/-- The value of a computation with the fixed hashes. -/
def fval {α : Type} (oa : OracleComp TwoHash α) : α := Id.run (simulateQ (fixedHashes f T) oa)

/-- The number of search queries of a computation with the fixed hashes. -/
noncomputable def fcnt {α : Type} (oa : OracleComp TwoHash α) : ℕ :=
  (Id.run (simulateQ (fixedHashes f T) (withQueryCost Signing.searchWeight oa))).2

theorem fst_counted {α : Type} (oa : OracleComp TwoHash α) :
    (Id.run (simulateQ (fixedHashes f T) (withQueryCost Signing.searchWeight oa))).1 =
      fval f T oa := by
  have h := congrArg (fun x ↦ Id.run (simulateQ (fixedHashes f T) x))
    (Signing.fst_map_withQueryCost Signing.searchWeight oa)
  simp only [simulateQ_map] at h
  exact h

theorem fval_bind {α β : Type} (oa : OracleComp TwoHash α) (g : α → OracleComp TwoHash β) :
    fval f T (oa >>= g) = fval f T (g (fval f T oa)) := by
  unfold fval
  rw [simulateQ_bind]
  rfl

theorem fcnt_bind {α β : Type} (oa : OracleComp TwoHash α) (g : α → OracleComp TwoHash β) :
    fcnt f T (oa >>= g) = fcnt f T oa + fcnt f T (g (fval f T oa)) := by
  rw [← fst_counted]
  unfold fcnt
  rw [Signing.withQueryCost_bind]
  simp only [simulateQ_bind, simulateQ_pure]
  rfl

theorem fcnt_map {α β : Type} (oa : OracleComp TwoHash α) (g : α → β) :
    fcnt f T (g <$> oa) = fcnt f T oa := by
  unfold fcnt
  rw [Signing.withQueryCost_map, simulateQ_map]
  rfl

theorem fval_hash (x : HashInput) :
    fval f T (Concrete.oracleHash x : OracleComp TwoHash HashOutput) = f x := by
  have h1 : (Concrete.oracleHash x : OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl x)) := rfl
  unfold fval
  rw [h1, simulateQ_spec_query]
  rfl

theorem fcnt_hash (x : HashInput) :
    fcnt f T (Concrete.oracleHash x : OracleComp TwoHash HashOutput) =
      Signing.searchWeight (.inl x) := by
  have h1 : (Concrete.oracleHash x : OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl x)) >>= pure := (bind_pure _).symm
  unfold fcnt
  rw [h1, Signing.withQueryCost_query_bind]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, Signing.withQueryCost_pure]
  rfl

/-- One attempt of a search: its query, then the success branch or the rest of the search. -/
theorem fcnt_search_succ {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) (n t : ℕ) :
    fcnt f T (Signing.search inputs decode success (n + 1) t) =
      Signing.searchWeight (.inl (inputs t)) + (match decode (f (inputs t)) with
        | some v => fcnt f T (success t v)
        | none => fcnt f T (Signing.search inputs decode success n (t + 1))) := by
  rw [Signing.search, fcnt_bind, fcnt_hash, fval_hash]
  cases decode (f (inputs t)) with
  | none => rfl
  | some v => exact congrArg _ (fcnt_map f T _ _)

theorem searchWeight_of_mem {x : HashInput} (h : x ∈ Signing.searchClass) :
    Signing.searchWeight (.inl x) = 1 := by
  rw [Signing.searchWeight]
  exact ite_eq_left h

/-- The computations of `sequenceDep` that returns a value: its count is at least their counts. -/
theorem fcnt_sequenceDep : ∀ {k : ℕ} {α : Fin k → Type}
    (comp : (i : Fin k) → OracleComp TwoHash (Option (α i))),
    fval f T (sequenceDep comp) ≠ none → ∑ i, fcnt f T (comp i) ≤ fcnt f T (sequenceDep comp)
  | 0, _, _ => fun _ ↦ by simp
  | k + 1, α, comp => fun h ↦ by
    unfold sequenceDep at h ⊢
    rw [fval_bind] at h
    rw [fcnt_bind, Fin.sum_univ_succ]
    rcases hhead : fval f T (comp 0) with _ | head
    · rw [hhead] at h
      exact absurd rfl h
    · rw [hhead] at h
      have h' : fval f T (sequenceDep (α := fun i ↦ α i.succ) fun i ↦ comp i.succ) ≠ none := by
        intro hn
        apply h
        show fval f T (sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) >>= _) = none
        rw [fval_bind, hn]
        rfl
      have ih := fcnt_sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) h'
      show _ ≤ _ + fcnt f T (sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) >>= _)
      rw [fcnt_bind]
      omega

/-- A layer makes at least the search queries of its counter search. -/
theorem fcnt_signLayer_ge (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    fcnt f T (otsSign sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay) sk.seed
      (fval f T (layerMessage sk index lay))) ≤ fcnt f T (Seeded.signLayer sk index lay) := by
  unfold Seeded.signLayer
  dsimp only
  rw [fcnt_bind, fcnt_bind]
  omega

/-- A signer that returns a signature makes at least the search queries of its four searches. -/
theorem fcnt_sign_ge (sk : Seeded.SecretKey) (msg : Message)
    (h : fval f T (Seeded.sign sk msg) ≠ none) :
    ∃ (r : Randomness) (i : Index),
      fval f T (signDigestLoop sk msg digestAttemptLimit
        (fval f T (deriveRandomizer sk.prf sk.parameter msg))) = some (r, i) ∧
      fcnt f T (signDigestLoop sk msg digestAttemptLimit
          (fval f T (deriveRandomizer sk.prf sk.parameter msg))) +
        ∑ lay : Layer, fcnt f T (otsSign sk.parameter lay
          (treeIndexAt (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay)
          (leafIndexAt (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay) sk.seed
          (fval f T (layerMessage sk
            (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay))) ≤
        fcnt f T (Seeded.sign sk msg) := by
  unfold Seeded.sign at h ⊢
  rw [fval_bind, fval_bind] at h
  rw [fcnt_bind, fcnt_bind]
  rcases hx : fval f T (signDigestLoop sk msg digestAttemptLimit
      (fval f T (deriveRandomizer sk.prf sk.parameter msg))) with _ | ⟨r, i⟩
  · rw [hx] at h
    exact absurd rfl h
  · rw [hx] at h
    refine ⟨r, i, rfl, ?_⟩
    dsimp only at h ⊢
    rw [fval_bind, fval_bind, fval_bind] at h
    rw [fcnt_bind, fcnt_bind, fcnt_bind]
    have hseq : fval f T (sequenceLayers fun lay ↦ Seeded.signLayer sk
        (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay) ≠ none := by
      intro hn
      rw [hn] at h
      exact h rfl
    have h1 := fcnt_sequenceDep f T (fun lay ↦ Seeded.signLayer sk
      (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay) hseq
    have h2 := Finset.sum_le_sum fun (lay : Layer) (_ : lay ∈ Finset.univ) ↦ fcnt_signLayer_ge f T sk
      (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay
    have h3 := h2.trans h1
    refine (Nat.add_le_add_left h3 _).trans ?_
    show _ + fcnt f T (sequenceLayers fun lay ↦ Seeded.signLayer sk
        (digestIndex (fval f T (messageDigest sk.parameter sk.root msg r))) lay) ≤ _
    omega

end Count

/-! ### The spec's side, with the hash calls of the proofs' algorithms run in `Id` -/

section Spec

variable [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id]

variable {H : Hashes Id} {T : HashInput → ShakeOutput}

omit [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
theorem tries_shape : @Shape Par.params := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The base randomizer. -/
theorem tries_base (hH : Agree H T) (prf : HashOutput) (P : PublicParameter) (msg : Message) :
    BitVec.ofNat digestBits (toNat ((H.keccak256 (bytesLE 32 prf ++ bytesLE hashBytes P ++ FRAME ++
      bytesLE 40 msg)).take N)) = deriveRandomizer (m := Id) prf P msg := by
  have hin : bytesLE 32 prf ++ bytesLE hashBytes P ++ FRAME ++ bytesLE 40 msg =
      randomizerHashInput prf P msg := by
    rw [randomizerHashInput, ← sign_frame, List.append_assoc]
  rw [hin, hH.keccak, sign_toNat_take, sign_length_bytesLE, sign_toNat_bytesLE32]
  have hp : (256 : ℕ) ^ (32 - N) = 2 ^ (hashOutputBits - digestBits) := by
    rw [show hashOutputBits - digestBits = 96 from rfl, show 32 - N = 12 from rfl]
    norm_num
  rw [hp]
  unfold deriveRandomizer truncateHashBE TargetSum.outputValue
  rfl

/-- What the bottom layer signs: the FORS key. -/
theorem tries_layerMessage_bottom (sk : Seeded.SecretKey) (index : Index) :
    layerMessage (m := Id) sk index bottomLayer =
      bytesLE hashBytes (forsKey (m := Id) sk.parameter index sk.seed) := by
  have hb : ¬ (bottomLayer : Layer).val + 1 < numLayers := by
    show ¬ ((2 : ℕ) + 1 < 3)
    omega
  unfold layerMessage keyMessage
  rw [dite_eq_right hb, Completeness.childTree_path_bottom]
  rfl

/-- What a layer above the bottom signs: the root of the tree below. -/
theorem tries_layerMessage_above (sk : Seeded.SecretKey) (index : Index) (lay : Layer)
    (h : lay.val + 1 < numLayers) :
    layerMessage (m := Id) sk index lay = bytesLE hashBytes (treeRoot (m := Id) sk.parameter
      ⟨lay.val + 1, h⟩ (treeIndexAt index ⟨lay.val + 1, h⟩) sk.seed) := by
  unfold layerMessage keyMessage
  rw [dite_eq_left h, Completeness.childTree_path_above index lay h]
  rfl

theorem tries_layerMessage_length (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    (layerMessage (m := Id) sk index lay).length = hashBytes := by
  unfold layerMessage keyMessage
  split <;> exact bytesLE_length _ _

omit [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
/-- The attempts of the spec's signer when its values are known. -/
theorem signTries_le_of (H : Hashes Id) (sk : SecretKey) (m R' : Bytes) (idx : ℕ) (indices : List ℕ)
    (M0 M1 M2 : Bytes)
    (h0 : Gen.randomizer H sk m ATTEMPTS (toNat ((H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)).take N)) =
      some (R', idx, indices))
    (hf : (Gen.forsSign H sk.P sk.S (position idx 0).1 (position idx 0).2 indices).1 = M0)
    (h1 : ∀ s M, Gen.signLayer H sk idx 0 M0 = some (s, M) → M = M1)
    (h2 : ∀ s M, Gen.signLayer H sk idx 1 M1 = some (s, M) → M = M2) :
    signTries H sk m ≤
      randomizerTries H sk m ATTEMPTS (toNat ((H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)).take N)) +
        (layerTries H sk idx 0 M0 + layerTries H sk idx 1 M1 + layerTries H sk idx 2 M2) := by
  unfold signTries
  simp only [sign_bind_id]
  rw [h0]
  simp only [hf]
  split
  · rename_i s M heq
    obtain rfl := h1 s M heq
    split
    · rename_i s' M' heq'
      obtain rfl := h2 s' M' heq'
      simp only [Id.run_pure]
      omega
    · simp only [Id.run_pure]
      omega
  · simp only [Id.run_pure]
    omega

/-- The spec's attempts are at most those of its four searches, on the proofs' layer messages. -/
theorem signTries_le_sum (hH : Agree H T) (sk : Seeded.SecretKey) (msg : Message) (r : Randomness)
    (i : Index)
    (hloop : signDigestLoop (m := Id) sk msg digestAttemptLimit
      (deriveRandomizer (m := Id) sk.prf sk.parameter msg) = some (r, i)) :
    signTries H (encSecretKey Par.b sk) (encMessage msg) ≤
      randomizerTries H (encSecretKey Par.b sk) (bytesLE 40 msg) ATTEMPTS
          (toNat ((H.keccak256 (bytesLE 32 sk.prf ++ bytesLE hashBytes sk.parameter ++ FRAME ++
            bytesLE 40 msg)).take N)) +
        ∑ lay : Layer, counterTries H (bytesLE hashBytes sk.parameter) (layerAddress lay)
          (treeIndexAt i lay).val (leafIndexAt i lay).val (layerMessage (m := Id) sk i lay) ATTEMPTS 0 := by
  have hrand := sign_randomizer_bridge hH sk msg ATTEMPTS (toNat ((H.keccak256 (bytesLE 32 sk.prf ++
    bytesLE hashBytes sk.parameter ++ FRAME ++ bytesLE 40 msg)).take N))
  rw [tries_base hH, ← tries_digestLimit, hloop, tries_digestLimit] at hrand
  have hb : (bottomLayer : Layer).val ≠ 0 := by
    show (2 : ℕ) ≠ 0
    omega
  have h1lt : 1 < numLayers := by
    show 1 < 3
    omega
  have h0lt : 0 + 1 < numLayers := h1lt
  have h2lt : 1 + 1 < numLayers := by
    show 1 + 1 < 3
    omega
  have hgen := signTries_le_of H (encSecretKey Par.b sk) (encMessage msg) _ _ _
    (bytesLE hashBytes (forsKey (m := Id) sk.parameter i sk.seed))
    (bytesLE hashBytes (treeRoot (m := Id) sk.parameter bottomLayer (treeIndexAt i bottomLayer) sk.seed))
    (bytesLE hashBytes (treeRoot (m := Id) sk.parameter ⟨1, h1lt⟩ (treeIndexAt i ⟨1, h1lt⟩) sk.seed))
    hrand
    (by
      rw [position_zero tries_shape i]
      exact congrArg Prod.fst (sign_forsSign_bridge hH sk.parameter i sk.seed _))
    (by
      intro s M heq
      have h := sign_signLayer_lower hH sk i bottomLayer hb
        (bytesLE hashBytes (forsKey (m := Id) sk.parameter i sk.seed))
      rw [show layerAddress bottomLayer = 0 from rfl] at h
      rw [h] at heq
      obtain ⟨cv, -, hcv⟩ := Option.map_eq_some_iff.mp heq
      exact (congrArg Prod.snd hcv).symm)
    (by
      intro s M heq
      have h := sign_signLayer_lower hH sk i ⟨1, h1lt⟩ (by show (1 : ℕ) ≠ 0; omega)
        (bytesLE hashBytes (treeRoot (m := Id) sk.parameter bottomLayer (treeIndexAt i bottomLayer)
          sk.seed))
      rw [show layerAddress (⟨1, h1lt⟩ : Layer) = 1 from rfl] at h
      rw [h] at heq
      obtain ⟨cv, -, hcv⟩ := Option.map_eq_some_iff.mp heq
      exact (congrArg Prod.snd hcv).symm)
  have e2 : layerTries H (encSecretKey Par.b sk) i.val 0
      (bytesLE hashBytes (forsKey (m := Id) sk.parameter i sk.seed)) =
      counterTries H (bytesLE hashBytes sk.parameter) (layerAddress bottomLayer)
        (treeIndexAt i bottomLayer).val (leafIndexAt i bottomLayer).val
        (layerMessage (m := Id) sk i bottomLayer) ATTEMPTS 0 := by
    have hp := position_bridge tries_shape i bottomLayer
    rw [show layerAddress bottomLayer = 0 from rfl] at hp
    rw [tries_layerMessage_bottom, layerTries, hp]
    rfl
  have e1 : layerTries H (encSecretKey Par.b sk) i.val 1
      (bytesLE hashBytes (treeRoot (m := Id) sk.parameter bottomLayer (treeIndexAt i bottomLayer)
        sk.seed)) =
      counterTries H (bytesLE hashBytes sk.parameter) (layerAddress (⟨1, h1lt⟩ : Layer))
        (treeIndexAt i ⟨1, h1lt⟩).val (leafIndexAt i ⟨1, h1lt⟩).val
        (layerMessage (m := Id) sk i ⟨1, h1lt⟩) ATTEMPTS 0 := by
    have hp := position_bridge tries_shape i ⟨1, h1lt⟩
    rw [show layerAddress (⟨1, h1lt⟩ : Layer) = 1 from rfl] at hp
    rw [tries_layerMessage_above sk i ⟨1, h1lt⟩ h2lt, layerTries, hp]
    rfl
  have e0 : layerTries H (encSecretKey Par.b sk) i.val 2
      (bytesLE hashBytes (treeRoot (m := Id) sk.parameter ⟨1, h1lt⟩ (treeIndexAt i ⟨1, h1lt⟩)
        sk.seed)) =
      counterTries H (bytesLE hashBytes sk.parameter) (layerAddress topLayer)
        (treeIndexAt i topLayer).val (leafIndexAt i topLayer).val
        (layerMessage (m := Id) sk i topLayer) ATTEMPTS 0 := by
    have hp := position_bridge tries_shape i topLayer
    rw [show layerAddress topLayer = 2 from rfl] at hp
    rw [tries_layerMessage_above sk i topLayer h0lt, layerTries, hp]
    rfl
  rw [e0, e1, e2] at hgen
  have hsum := Fin.sum_univ_three (fun lay : Layer ↦ counterTries H (bytesLE hashBytes sk.parameter)
    (layerAddress lay) (treeIndexAt i lay).val (leafIndexAt i lay).val
    (layerMessage (m := Id) sk i lay) ATTEMPTS 0)
  refine hgen.trans (Nat.add_le_add_left (le_of_eq ?_) _)
  refine Eq.trans ?_ hsum.symm
  exact (by omega : ∀ a b c : ℕ, a + b + c = c + b + a) _ _ _

end Spec

/-! ### The proofs' side, and the comparison -/

section Compare

variable [Par] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput) {H : Hashes Id}

/-- The attempts of the spec's randomizer search are search queries of the proofs' search. -/
theorem randomizerTries_le (hH : @Agree _ (idHash f) (idShake T) H T) (sk : Seeded.SecretKey)
    (msg : Message) (R0 : Randomness) {γ : Type} (success : ℕ → Index → OracleComp TwoHash γ) :
    ∀ n t Rn : ℕ, BitVec.ofNat digestBits Rn = R0 + BitVec.ofNat digestBits t →
      randomizerTries H (encSecretKey Par.b sk) (bytesLE 40 msg) n Rn ≤
        fcnt f T (Signing.search (Signing.digestInputs sk msg R0) Signing.landDecode success n t)
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, t, Rn, hR => by
    let _ := idHash f
    let _ := idShake T
    have hbe : be N Rn = bytesBE hashBytes (BitVec.ofNat digestBits Rn) := sign_be_eq 20 Rn
    have hnext : BitVec.ofNat digestBits ((Rn + 1) % 2 ^ (8 * N)) =
        R0 + BitVec.ofNat digestBits (t + 1) := by
      rw [show BitVec.ofNat digestBits ((Rn + 1) % 2 ^ (8 * N)) = BitVec.ofNat digestBits Rn + 1 from
        sign_ofNat_succ digestBits Rn, hR, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have hd := sign_digest_bridge hH sk.parameter sk.root msg (BitVec.ofNat digestBits Rn)
    have hin : Signing.digestInputs sk msg R0 t =
        messageDigestInput sk.parameter sk.root msg (BitVec.ofNat digestBits Rn) := by
      rw [hR]
      rfl
    have hidx : digestIndex (messageDigest (m := Id) sk.parameter sk.root msg
        (BitVec.ofNat digestBits Rn)) = blockIndex (f (Signing.digestInputs sk msg R0 t)) := by
      rw [sign_messageDigest_eq, digestIndex_truncate, hin]
      rfl
    have hcond : ((position (Id.run (Gen.digest H (be N Rn) (encSecretKey Par.b sk).P
        (encSecretKey Par.b sk).root (bytesLE 40 msg))).1 2).2 < 2 ^ (encSecretKey Par.b sk).b) ↔
        Landed (blockIndex (f (Signing.digestInputs sk msg R0 t))) := by
      rw [hbe]
      show (position (Gen.digest H (bytesBE hashBytes (BitVec.ofNat digestBits Rn))
        (bytesLE hashBytes sk.parameter) (bytesLE hashBytes sk.root) (bytesLE 40 msg)).1 2).2 <
          2 ^ Par.b ↔ _
      rw [hd, ← hidx]
      exact sign_landed_iff _
    rw [randomizerTries, fcnt_search_succ,
      searchWeight_of_mem
      (Signing.digestClass_subset_searchClass (Signing.digestInputs_mem sk msg R0 t))]
    by_cases hl : Landed (blockIndex (f (Signing.digestInputs sk msg R0 t)))
    · rw [ite_eq_left (hcond.mpr hl)]
      omega
    · rw [ite_eq_right (fun h ↦ hl (hcond.mp h))]
      have hdec : Signing.landDecode (f (Signing.digestInputs sk msg R0 t)) = none := ite_eq_right hl
      rw [hdec]
      exact Nat.add_le_add_left (randomizerTries_le hH sk msg R0 success n (t + 1) _ hnext) 1

/-- The attempts of the spec's counter search are search queries of the proofs' search. -/
theorem counterTries_le (hH : @Agree _ (idHash f) (idShake T) H T) (P : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (M : HashInput) (hM : M.length = hashBytes) {γ : Type}
    (success : ℕ → Encoding → OracleComp TwoHash γ) :
    ∀ n c : ℕ, counterTries H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M n c ≤
      fcnt f T (Signing.search (Completeness.encodeInput P lay tree leaf M)
        TargetSum.decodeOutput success n c)
  | 0, _ => Nat.zero_le _
  | n + 1, c => by
    let _ := idHash f
    let _ := idShake T
    have hd := sign_digits_bridge hH P lay tree leaf M c
    have hcond : (Id.run (Gen.digits H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M
        (be 4 c))).sum = Spec.T ↔
        TargetSum.Valid (TargetSum.outputEncoding (f (Completeness.encodeInput P lay tree leaf M c))) := by
      show (Gen.digits H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M (be 4 c)).sum =
        Spec.T ↔ _
      rw [hd, List.sum_ofFn]
      exact Iff.rfl
    rw [counterTries, fcnt_search_succ, searchWeight_of_mem
      (Signing.encodingClass_subset_searchClass lay (Signing.encodeInput_mem P lay tree leaf M hM c))]
    by_cases hv : TargetSum.Valid (TargetSum.outputEncoding
        (f (Completeness.encodeInput P lay tree leaf M c)))
    · rw [ite_eq_left (hcond.mpr hv)]
      omega
    · rw [ite_eq_right (fun h ↦ hv (hcond.mp h))]
      have hdec : TargetSum.decodeOutput (f (Completeness.encodeInput P lay tree leaf M c)) = none :=
        ite_eq_right hv
      rw [hdec]
      exact Nat.add_le_add_left (counterTries_le hH P lay tree leaf M hM success n (c + 1)) 1

/-- The spec's search attempts are at most the search queries of a proofs' signer that succeeds. -/
theorem signTries_le_fcnt (hH : @Agree _ (idHash f) (idShake T) H T) (sk : Seeded.SecretKey)
    (msg : Message) (h : fval f T (Seeded.sign sk msg) ≠ none) :
    signTries H (encSecretKey Par.b sk) (encMessage msg) ≤ fcnt f T (Seeded.sign sk msg) := by
  let _ := idHash f
  let _ := idShake T
  obtain ⟨r, i, hloop, hcount⟩ := fcnt_sign_ge f T sk msg h
  have hbase : fval f T (deriveRandomizer sk.prf sk.parameter msg) =
      deriveRandomizer (m := Id) sk.prf sk.parameter msg :=
    (fixedHom f T).map_deriveRandomizer _ _ _
  have hloopId : fval f T (signDigestLoop sk msg digestAttemptLimit
      (deriveRandomizer (m := Id) sk.prf sk.parameter msg)) =
      signDigestLoop (m := Id) sk msg digestAttemptLimit
        (deriveRandomizer (m := Id) sk.prf sk.parameter msg) :=
    (fixedHom f T).map_signDigestLoop sk msg _ _
  have hmd : fval f T (messageDigest sk.parameter sk.root msg r) =
      messageDigest (m := Id) sk.parameter sk.root msg r :=
    (fixedHom f T).map_messageDigest _ _ _ _
  have hlm : ∀ lay : Layer, fval f T (layerMessage sk i lay) = layerMessage (m := Id) sk i lay :=
    fun lay ↦ (fixedHom f T).map_layerMessage sk i lay
  rw [hbase, hloopId] at hloop
  obtain ⟨hi, -⟩ := sign_signDigestLoop_some sk msg _ _ r i hloop
  rw [hmd, ← hi, hbase] at hcount
  have hS := signTries_le_sum hH sk msg r i hloop
  obtain ⟨base, hb⟩ : ∃ base : Randomness,
      deriveRandomizer (m := Id) sk.prf sk.parameter msg = base := ⟨_, rfl⟩
  rw [hb] at hcount
  have hA := randomizerTries_le f T hH sk msg base
    (fun t index ↦ pure (base + BitVec.ofNat digestBits t, index)) ATTEMPTS 0
    (toNat ((H.keccak256 (bytesLE 32 sk.prf ++ bytesLE hashBytes sk.parameter ++ FRAME ++
      bytesLE 40 msg)).take N)) (by rw [tries_base hH, hb]; simp)
  rw [← tries_digestLimit, ← Signing.signDigestLoop_eq_search, tries_digestLimit] at hA
  rw [tries_digestLimit] at hcount
  have hB : ∀ lay : Layer, counterTries H (bytesLE hashBytes sk.parameter) (layerAddress lay)
      (treeIndexAt i lay).val (leafIndexAt i lay).val (layerMessage (m := Id) sk i lay) ATTEMPTS 0 ≤
      fcnt f T (otsSign sk.parameter lay (treeIndexAt i lay) (leafIndexAt i lay) sk.seed
        (fval f T (layerMessage sk i lay))) := by
    intro lay
    rw [hlm]
    unfold otsSign
    rw [tries_encodingLimit, Signing.otsSignFrom_eq_search]
    exact counterTries_le f T hH sk.parameter lay _ _ _ (tries_layerMessage_length sk i lay) _ ATTEMPTS 0
  have hsum := Finset.sum_le_sum fun (lay : Layer) (_ : lay ∈ Finset.univ) ↦ hB lay
  omega

end Compare

/-! ### The statements -/

/-- Its signature is the value of the signer under the fixed hashes. -/
theorem oldSearches_fst_eq [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (sk : Seeded.SecretKey) (m : Message) :
    (oldSearches f T sk m).1 = fval f T (Seeded.sign sk m) := by
  unfold oldSearches
  exact fst_counted f T _

/-- Its count is the count of the signer under the fixed hashes. -/
theorem oldSearches_snd_eq [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (sk : Seeded.SecretKey) (m : Message) :
    (oldSearches f T sk m).2 = fcnt f T (Seeded.sign sk m) := by
  unfold oldSearches fcnt
  rfl

/-- Its signature is the signer's. -/
theorem oldSearches_fst [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (sk : Seeded.SecretKey) (m : Message) :
    (oldSearches f T sk m).1 = @Seeded.sign _ Id _ (idHash f) (idShake T) sk m :=
  (oldSearches_fst_eq f T sk m).trans (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ _ (idHash f)
    (idShake T) (fixedHom f T) sk m)

/-- The spec's search attempts are at most the search queries of a proofs' signer that succeeds. -/
theorem signTries_le_searches (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T) (seed : MasterSeed)
    (m : Message)
    (hsome : (@oldSearches p.params f T (@Seeded.keygenFromSeed p.params Id _ (idHash f)
      (@idShake p.params T) seed).2 m).1 ≠ none) :
    signTries H (@encSecretKey p.params p.b (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) seed).2) (encMessage m) ≤
      (@oldSearches p.params f T (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) seed).2 m).2 := by
  rw [@oldSearches_fst_eq p.params] at hsome
  rw [@oldSearches_snd_eq p.params]
  cases p
  · have hA : @Agree (Profile.par .standard) (idHash f) (@idShake (Profile.params .standard) T) H T :=
      @Agree.mk (Profile.par .standard) (idHash f) (@idShake (Profile.params .standard) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @signTries_le_fcnt (Profile.par .standard) f T H hA _ m hsome
  · have hA : @Agree (Profile.par .automated) (idHash f) (@idShake (Profile.params .automated) T) H T :=
      @Agree.mk (Profile.par .automated) (idHash f) (@idShake (Profile.params .automated) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @signTries_le_fcnt (Profile.par .automated) f T H hA _ m hsome

end leanSphincs.Spec
