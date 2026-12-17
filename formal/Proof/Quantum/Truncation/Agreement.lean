module

public import Proof.Quantum.Truncation.Signer
public import Proof.Classification.Reference
public import Proof.Quantum.Selection.Good
public import Proof.Scheme.Correctness

@[expose] public section

/-!
# The analysis signer agrees with the real signer off the bad static tables

Under a fixed Keccak-256 function `f` and a SHAKE256 table, the truncated signer `signWith wcut L`
returns exactly what the real signer returns (a signature or a failure), for every message, as soon
as

* every WOTS+C key on the path of a kept index finds a counter for its canonical message among its
  first `wcut` counters, and
* every window of `L` consecutive randomizers (modulo `2^(8 n)`, so across wraparound) from every
  start, for every message, contains a landing digest.

Both conditions are static: they read `f` at inputs fixed by the public key, the seed and the key's
canonical messages, not at anything chosen by an adversary. The signer is a function of the message,
so the agreement holds for every sequence of requests, repeated or failing ones included.

Each WOTS+C key signs a fixed value: its canonical message (`SignatureWitness.canonicalMessage`, the
FORS key or the root of the tree below), which depends on the key alone and not on the FORS leaves
that a signature discloses. Its counter and word are the reference selection of
`Proof/Classification/Reference.lean`, whichever cutoff the signer uses.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Truncation

variable [Params]

open Concrete Seeded Security

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-! ### The layer signature depends on the key alone -/

section Generic

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- Two indices with the same key at a layer get the same layer signature, as computations. -/
theorem signLayerWith_keyAt (wcut : ℕ) (secretKey : SecretKey) {i j : Index} {lay : Layer}
    (h : keyAt i lay = keyAt j lay) :
    (signLayerWith wcut secretKey i lay : m (Option (LayerSignature lay))) =
      signLayerWith wcut secretKey j lay := by
  have ht : treeIndexAt i lay = treeIndexAt j lay := (Prod.mk.inj (Prod.mk.inj h).2).1
  have hl : leafIndexAt i lay = leafIndexAt j lay := (Prod.mk.inj (Prod.mk.inj h).2).2
  simp only [signLayerWith, layerMessage, ht, hl]

end Generic

variable [ShakeTable] (f : QueryImpl HashSpec Id)

/-! ### Longer searches return what shorter searches find -/

omit [ShakeTable] in
theorem eval_signDigestLoop_add (secretKey : SecretKey) (message : Message) :
    ∀ (attempts more : ℕ) (start : Randomness) {found : Randomness × Index},
      evalWithAnswerFn f (signDigestLoop secretKey message attempts start
        : OracleComp HashSpec (Option (Randomness × Index))) = some found →
      evalWithAnswerFn f (signDigestLoop secretKey message (attempts + more) start
        : OracleComp HashSpec (Option (Randomness × Index))) = some found := by
  intro attempts
  induction attempts with
  | zero => intro more start found h; simp [Seeded.signDigestLoop] at h
  | succ attempts ih =>
      intro more start found h
      rw [Nat.add_right_comm]
      simp only [Seeded.signDigestLoop, evalWithAnswerFn_bind] at h ⊢
      cases hatt : evalWithAnswerFn f (signAttempt secretKey message start
          : OracleComp HashSpec (Option Index)) with
      | none => rw [hatt] at h; exact ih more (start + 1) h
      | some index => rw [hatt] at h; exact h

omit [ShakeTable] in
theorem eval_signDigestLoop_mono (secretKey : SecretKey) (message : Message)
    {attempts attempts' : ℕ} (hle : attempts ≤ attempts') (start : Randomness)
    {found : Randomness × Index}
    (h : evalWithAnswerFn f (signDigestLoop secretKey message attempts start
      : OracleComp HashSpec (Option (Randomness × Index))) = some found) :
    evalWithAnswerFn f (signDigestLoop secretKey message attempts' start
      : OracleComp HashSpec (Option (Randomness × Index))) = some found := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact eval_signDigestLoop_add f secretKey message attempts more start h

/-! ### The static windows -/

/-- Every window of `L` consecutive randomizers, for every message and every start, contains a
randomizer whose digest call lands. -/
def WindowsGood (parameter : PublicParameter) (root : Digest) (L : ℕ) : Prop :=
  ∀ (message : Message) (start : Randomness), ∃ k < L,
    Landed (blockIndex (f (messageDigestInput parameter root message (start + BitVec.ofNat _ k))))

omit [ShakeTable] in
theorem eval_signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    evalWithAnswerFn f (signAttempt secretKey message randomness : OracleComp HashSpec (Option Index)) =
      if Landed (blockIndex (f (messageDigestInput secretKey.parameter secretKey.root message
          randomness))) then
        some (blockIndex (f (messageDigestInput secretKey.parameter secretKey.root message randomness)))
      else none := by
  simp only [signAttempt, messageDigestCall, evalWithAnswerFn_bind, Completeness.eval_oracleHash]
  by_cases hl : Landed (blockIndex (f (messageDigestInput secretKey.parameter secretKey.root message
      randomness)))
  · simp only [hl, ↓reduceIte, evalWithAnswerFn_pure]
  · simp only [hl, ↓reduceIte, evalWithAnswerFn_pure]

omit [ShakeTable] in
theorem randomness_succ_add (start : Randomness) (k : ℕ) :
    start + 1 + BitVec.ofNat _ k = start + BitVec.ofNat _ (k + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]
  rfl

omit [ShakeTable] in
/-- A scan of `L` randomizers that meets a landing digest call returns. -/
theorem eval_signDigestLoop_isSome (secretKey : SecretKey) (message : Message) :
    ∀ (L : ℕ) (start : Randomness), (∃ k < L, Landed (blockIndex (f (messageDigestInput
        secretKey.parameter secretKey.root message (start + BitVec.ofNat _ k))))) →
      ∃ found, evalWithAnswerFn f (signDigestLoop secretKey message L start
        : OracleComp HashSpec (Option (Randomness × Index))) = some found := by
  intro L
  induction L with
  | zero => intro start ⟨k, hk, _⟩; omega
  | succ L ih =>
      intro start ⟨k, hk, hland⟩
      simp only [Seeded.signDigestLoop, evalWithAnswerFn_bind, eval_signAttempt]
      by_cases hl : Landed (blockIndex (f (messageDigestInput secretKey.parameter secretKey.root
          message start)))
      · simp only [hl, ↓reduceIte, evalWithAnswerFn_pure]
        exact ⟨_, rfl⟩
      · simp only [hl, ↓reduceIte]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
          rcases k with _ | j
          · have h0 : start + BitVec.ofNat digestBits 0 = start := by simp
            rw [h0] at hland
            exact absurd hland hl
          · exact ⟨j, rfl⟩
        exact ih (start + 1) ⟨j, by omega, by rwa [randomness_succ_add]⟩

/-! ### Agreement -/

/-- The layer signature of a key whose canonical message has a counter among the first `wcut`:
the counter and the chains of the first encoding. -/
theorem eval_signLayerWith (wcut : ℕ) (secretKey : SecretKey) (index : Index) (lay : Layer)
    {found : Counter × Encoding}
    (h : Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay) wcut 0 =
        some found) :
    evalWithAnswerFn f (signLayerWith wcut secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) =
      some ⟨found.1, fun chain => evalWithAnswerFn f (chainWalk secretKey.parameter lay
          (treeIndexAt index lay) (leafIndexAt index lay) chain 0 (found.2 chain).val
          (Prefix.derivedSecrets f secretKey.parameter secretKey.seed
            (lay, treeIndexAt index lay, leafIndexAt index lay, chain)) : OracleComp HashSpec Digest),
        evalWithAnswerFn f (layerPath secretKey lay (treeIndexAt index lay) (leafIndexAt index lay)
          : OracleComp HashSpec (Fin (layerHeight lay) → Digest))⟩ := by
  have hm : evalWithAnswerFn f (layerMessage secretKey index lay : OracleComp HashSpec HashInput) =
      SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay := rfl
  simp only [signLayerWith, evalWithAnswerFn_bind, hm, Prefix.otsSignFrom_eq_firstEncoding, h,
    Option.map_some, evalWithAnswerFn_pure]

/-- On a good key the truncated layer signer and the real one agree. -/
theorem eval_signLayerWith_eq (wcut : ℕ) (hw : wcut ≤ encodingAttemptLimit) (secretKey : SecretKey)
    (index : Index) (lay : Layer)
    (hkey : (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed
        index lay) wcut 0).isSome) :
    evalWithAnswerFn f (signLayerWith wcut secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) =
      evalWithAnswerFn f (Seeded.signLayer secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) := by
  obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp hkey
  rw [signLayer_eq_signLayerWith, eval_signLayerWith f wcut secretKey index lay hfound,
    eval_signLayerWith f encodingAttemptLimit secretKey index lay
      ((Selection.firstEncoding_mono f _ _ _ _ _ wcut _ 0 hw hkey).trans hfound)]

/-- **Agreement.** If every key on the path of a kept index finds a counter among its first `wcut`
and every window of `L` randomizers lands, the truncated signer returns what the real signer
returns, for every message. -/
theorem eval_signWith_eq_sign (wcut L : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (message : Message) :
    evalWithAnswerFn f (signWith wcut L secretKey message : OracleComp HashSpec (Option Signature)) =
      evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) := by
  rw [sign_eq_signWith]
  obtain ⟨⟨r, i⟩, hloop⟩ := eval_signDigestLoop_isSome f secretKey message L
    (evalWithAnswerFn f (deriveRandomizer secretKey.prf secretKey.parameter message
      : OracleComp HashSpec Randomness)) (hwin message _)
  have hloop' := eval_signDigestLoop_mono f secretKey message hL _ hloop
  have hland : Landed (digestIndex (evalWithAnswerFn f (messageDigest secretKey.parameter
      secretKey.root message r : OracleComp HashSpec MessageDigest))) :=
    Completeness.signDigestLoop_spec f secretKey message L _ hloop
  have hlayers : ∀ lay : Layer,
      evalWithAnswerFn f (signLayerWith wcut secretKey (digestIndex (evalWithAnswerFn f
        (messageDigest secretKey.parameter secretKey.root message r
          : OracleComp HashSpec MessageDigest))) lay
        : OracleComp HashSpec (Option (LayerSignature lay))) =
      evalWithAnswerFn f (signLayerWith encodingAttemptLimit secretKey (digestIndex (evalWithAnswerFn f
        (messageDigest secretKey.parameter secretKey.root message r
          : OracleComp HashSpec MessageDigest))) lay
        : OracleComp HashSpec (Option (LayerSignature lay))) :=
    fun lay => eval_signLayerWith_eq f wcut hw secretKey _ lay (hkeys _ hland lay)
  simp only [signWith, evalWithAnswerFn_bind, hloop, hloop', sequenceLayers,
    Completeness.eval_sequenceDep, hlayers]

/-- The agreement as signing oracles: the two signers are the same function of the message, so
every interaction, with repeated or failing requests, sees the same answers. -/
theorem eval_signWith_funext (wcut L : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) :
    (fun message => evalWithAnswerFn f (signWith wcut L secretKey message
        : OracleComp HashSpec (Option Signature))) =
      fun message => evalWithAnswerFn f (Seeded.sign secretKey message
        : OracleComp HashSpec (Option Signature)) :=
  funext (eval_signWith_eq_sign f wcut L hw hL secretKey hkeys hwin)

/-- The agreement on a request sequence. -/
theorem eval_signWith_map (wcut L : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (requests : List Message) :
    requests.map (fun message => evalWithAnswerFn f (signWith wcut L secretKey message
        : OracleComp HashSpec (Option Signature))) =
      requests.map fun message => evalWithAnswerFn f (Seeded.sign secretKey message
        : OracleComp HashSpec (Option Signature)) := by
  rw [eval_signWith_funext f wcut L hw hL secretKey hkeys hwin]

/-- On the good tables no search of the truncated signer fails: it returns a signature. -/
theorem eval_signWith_isSome (wcut L : ℕ) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (message : Message) :
    (evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature))).isSome := by
  obtain ⟨⟨r, i⟩, hloop⟩ := eval_signDigestLoop_isSome f secretKey message L
    (evalWithAnswerFn f (deriveRandomizer secretKey.prf secretKey.parameter message
      : OracleComp HashSpec Randomness)) (hwin message _)
  have hland : Landed (digestIndex (evalWithAnswerFn f (messageDigest secretKey.parameter
      secretKey.root message r : OracleComp HashSpec MessageDigest))) :=
    Completeness.signDigestLoop_spec f secretKey message L _ hloop
  have hall : ∀ lay : Layer, (evalWithAnswerFn f (signLayerWith wcut secretKey
      (digestIndex (evalWithAnswerFn f (messageDigest secretKey.parameter secretKey.root message r
        : OracleComp HashSpec MessageDigest))) lay
      : OracleComp HashSpec (Option (LayerSignature lay)))).isSome := by
    intro lay
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (hkeys _ hland lay)
    rw [eval_signLayerWith f wcut secretKey _ lay hfound]
    rfl
  simp only [signWith, evalWithAnswerFn_bind, hloop, sequenceLayers, Completeness.eval_sequenceDep,
    Completeness.allSome, dite_eq_left hall, evalWithAnswerFn_pure, Option.isSome_some]

/-- On the good tables the real signer never fails. -/
theorem eval_sign_isSome (wcut L : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (message : Message) :
    (evalWithAnswerFn f (Seeded.sign secretKey message
      : OracleComp HashSpec (Option Signature))).isSome := by
  rw [← eval_signWith_eq_sign f wcut L hw hL secretKey hkeys hwin]
  exact eval_signWith_isSome f wcut L secretKey hkeys hwin message

/-! ### The fixed signed node -/

/-- **Fixed signed node.** The key of layer `lay` on the path of `index` signs its canonical message
(`canonicalMessage`, a function of the key alone: the FORS key or the root of the tree below), with
the counter and the word of the reference selection, under the truncated and the real signer
alike. -/
theorem eval_signLayer_reference (wcut : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (secretKey : SecretKey) (index : Index) (lay : Layer)
    (hkey : (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed
        index lay) wcut 0).isSome) :
    ∃ counter : Counter,
      ReferenceChoice.selection f secretKey.parameter lay (SignatureWitness.keyTree index lay)
          (SignatureWitness.keyLeaf index lay)
          (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay) =
        some (counter, SignatureWitness.chosenWord f secretKey.parameter secretKey.seed index lay) ∧
      SignatureWitness.chosenCounter f secretKey.parameter secretKey.seed index lay = some counter ∧
      evalWithAnswerFn f (signLayerWith wcut secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) =
        some ⟨counter, fun chain => evalWithAnswerFn f (chainWalk secretKey.parameter lay
            (treeIndexAt index lay) (leafIndexAt index lay) chain 0
            (SignatureWitness.chosenWord f secretKey.parameter secretKey.seed index lay chain).val
            (Prefix.derivedSecrets f secretKey.parameter secretKey.seed
              (lay, treeIndexAt index lay, leafIndexAt index lay, chain)) : OracleComp HashSpec Digest),
          evalWithAnswerFn f (layerPath secretKey lay (treeIndexAt index lay) (leafIndexAt index lay)
            : OracleComp HashSpec (Fin (layerHeight lay) → Digest))⟩ ∧
      evalWithAnswerFn f (Seeded.signLayer secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) =
        evalWithAnswerFn f (signLayerWith wcut secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) := by
  obtain ⟨⟨counter, word⟩, hfound⟩ := Option.isSome_iff_exists.mp hkey
  have hsel : ReferenceChoice.selection f secretKey.parameter lay (SignatureWitness.keyTree index lay)
      (SignatureWitness.keyLeaf index lay)
      (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay) =
        some (counter, word) :=
    (Selection.firstEncoding_mono f _ _ _ _ _ wcut _ 0 hw hkey).trans hfound
  have hword : SignatureWitness.chosenWord f secretKey.parameter secretKey.seed index lay = word :=
    ReferenceChoice.word_of_some f _ _ _ _ _ counter word hsel
  refine ⟨counter, ?_, ?_, ?_, (eval_signLayerWith_eq f wcut hw secretKey index lay hkey).symm⟩
  · rw [hsel, hword]
  · simp only [SignatureWitness.chosenCounter, hsel, Option.map_some]
  · rw [eval_signLayerWith f wcut secretKey index lay hfound, hword]

end leanSphincs.Quantum.Truncation
