module

public import Proof.Classification.Signature
public import Proof.Reduction.ShortInputs

@[expose] public section

/-! # The verifier's queries are short and never 112 bytes

Every input the typed verifier (`Concrete.verify`) queries, at any fixed Keccak-256, any public key,
message and signature, has at most `842` bytes and is not `112` bytes long (`fit_of_mem_trace`): a
tweakable hash `P ‖ ADRS ‖ x` has `42 + |x|` bytes with `|x| ∈ {20, 40, 340, 800}` or an encoding
payload of at most `24` bytes, and the message digest `R ‖ P ‖ root ‖ FRAME ‖ m` has `120`. So the
verifier's trace lies where `address` is injective and where the private game's Keccak-256 is the
public digest oracle (`PRF_msg`, the only `112`-byte input, is never read).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open leanSphincs.Security leanSphincs.Security.Short Concrete OracleComp

variable [Params]

/-- An input of at most `842` bytes, other than `112`. -/
def Fit (x : HashInput) : Prop := x.length ≤ 842 ∧ x.length ≠ 112

variable [ShakeTable]

/-- Every queried input on every execution fits. -/
def Avoid {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  ∀ f : QueryImpl HashSpec Id, ∀ x ∈ queriedInputs f oa, Fit x

omit [ShakeTable] in
theorem Avoid.pure' {α : Type} (a : α) : Avoid (pure a : OracleComp HashSpec α) := fun f x hx ↦ by
  simp at hx

omit [ShakeTable] in
theorem Avoid.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Avoid oa) (hn : ∀ a, Avoid (next a)) : Avoid (oa >>= next) := fun f x hx ↦ by
  rw [queriedInputs_bind, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h f x hx
  · exact hn _ f x hx

omit [ShakeTable] in
theorem Avoid.ite {α : Type} (c : Prop) [Decidable c] {a b : OracleComp HashSpec α}
    (ha : Avoid a) (hb : Avoid b) : Avoid (if c then a else b) := by
  split
  · exact ha
  · exact hb

omit [ShakeTable] in
theorem Avoid.query {x : HashInput} (h : Fit x) :
    Avoid (oracleHash x : OracleComp HashSpec HashOutput) := fun f y hy ↦ by
  simp only [oracleHash, HasQuery.query] at hy
  rw [← bind_pure (liftM _), queriedInputs_query_bind, queriedInputs_pure] at hy
  rw [List.mem_singleton.mp hy]
  exact h

omit [ShakeTable] in
theorem Avoid.tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (h1 : payload.length ≤ 800) (h2 : payload.length ≠ 70) :
    Avoid (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  refine Avoid.bind (Avoid.query ?_) fun _ ↦ Avoid.pure' _
  have := hashBytes_eq
  simp only [Fit, Short.tweakableHashInput_length]
  omega

omit [ShakeTable] in
theorem Avoid.sequenceFin {α : Type} {n : Nat} (c : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Avoid (c i)) : Avoid (Concrete.sequenceFin c) := by
  induction n with
  | zero => exact Avoid.pure' _
  | succ n ih =>
    rw [Concrete.sequenceFin]
    exact Avoid.bind (h 0) fun _ ↦ Avoid.bind (ih _ fun i ↦ h i.succ) fun _ ↦ Avoid.pure' _

omit [ShakeTable] in
theorem Avoid.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Avoid (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, _ => Avoid.pure' _
  | steps + 1, value => by
    rw [Concrete.chainWalk]
    refine Avoid.bind (Avoid.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
    intro previous
    have := hashBytes_eq
    split
    · exact Avoid.tweakableHash _ _ _ (by rw [bytes16_length]; omega)
        (by rw [bytes16_length]; omega)
    · exact Avoid.pure' _

omit [ShakeTable] in
theorem Avoid.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter) :
    Avoid (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  unfold ShortMessage at hmsg
  refine Avoid.bind (Avoid.query ?_) fun _ ↦ Avoid.pure' _
  have := hashBytes_eq
  have hb : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  simp only [Fit, Short.tweakableHashInput_length, List.length_append]
  omega

omit [ShakeTable] in
theorem Avoid.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Avoid (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) := by
  have := hashBytes_eq
  have := numChains_eq
  exact Avoid.tweakableHash _ _ _ (by rw [leafPayload_length, hashBytes_eq, numChains_eq])
    (by rw [leafPayload_length, hashBytes_eq, numChains_eq]; decide)

omit [ShakeTable] in
theorem Avoid.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter)
    (values : ChainIndex → Digest) :
    Avoid (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Avoid.bind (Avoid.encode _ _ _ _ _ hmsg _) ?_
  intro encoding
  cases encoding with
  | none => exact Avoid.pure' _
  | some encoding =>
    exact Avoid.bind (Avoid.sequenceFin _ fun _ ↦ Avoid.chainWalk _ _ _ _ _ _ _ _)
      fun _ ↦ Avoid.bind (Avoid.leafHash _ _ _ _ _) fun _ ↦ Avoid.pure' _

omit [ShakeTable] in
theorem Avoid.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels value, Avoid (Concrete.treeFold parameter lay tree leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, _ => Avoid.pure' _
  | levels + 1, value => by
    rw [Concrete.treeFold]
    refine Avoid.bind (Avoid.treeFold parameter lay tree leaf path levels value) ?_
    intro current
    have := hashBytes_eq
    split <;> exact Avoid.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
      (by rw [nodePayload_length]; omega)

omit [ShakeTable] in
theorem Avoid.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Avoid (Concrete.forsFold parameter index κ leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, _ => Avoid.pure' _
  | levels + 1, value => by
    rw [Concrete.forsFold]
    refine Avoid.bind (Avoid.forsFold parameter index κ leaf path levels value) ?_
    intro current
    have := hashBytes_eq
    dsimp only
    split_ifs
    · exact Avoid.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
        (by rw [nodePayload_length]; omega)
    · exact Avoid.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
        (by rw [nodePayload_length]; omega)
    · exact Avoid.pure' _

omit [ShakeTable] in
theorem Avoid.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    Avoid (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover
  have := hashBytes_eq
  have := numChains_eq
  have := Params.forsTrees_le
  refine Avoid.bind (Avoid.sequenceFin _ fun κ ↦ Avoid.bind
    (Avoid.tweakableHash _ _ _ (by rw [bytes16_length]; omega) (by rw [bytes16_length]; omega))
    fun _ ↦ Avoid.forsFold _ _ _ _ _ _ _) fun _ ↦ ?_
  exact Avoid.tweakableHash _ _ _ (by rw [rootsPayload_length, hashBytes_eq]; omega)
    (by rw [rootsPayload_length, hashBytes_eq]; omega)

omit [ShakeTable] in
theorem Avoid.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Avoid (Concrete.messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest
  refine Avoid.bind (Avoid.sequenceFin _ fun _ ↦ ?_) fun _ ↦ Avoid.pure' _
  unfold Concrete.messageDigestCall
  refine Avoid.query ?_
  have := hashBytes_eq
  simp only [Fit, messageDigestInput_length']
  omega

omit [ShakeTable] in
theorem Avoid.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput), ShortMessage message →
      Avoid (Concrete.verifyLayers parameter index signature n message :
        OracleComp HashSpec (Option Digest))
  | 0, _, _ => Avoid.pure' _
  | n + 1, message, hmsg => by
    rw [Concrete.verifyLayers]
    split
    · refine Avoid.bind (Avoid.otsLeaf _ _ _ _ _ hmsg _ _) ?_
      intro value
      cases value with
      | none => exact Avoid.pure' _
      | some value =>
        refine Avoid.bind (Avoid.treeFold _ _ _ _ _ _ value) fun root ↦ ?_
        split
        · exact Avoid.pure' _
        · exact Avoid.verifyLayers parameter index signature n _ (shortMessage_root root)
    · exact Avoid.pure' _

omit [ShakeTable] in
theorem Avoid.verify (pk : PublicKey) (message : Message) (signature : Signature) :
    Avoid (Concrete.verify pk message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Avoid.bind (Avoid.messageDigest _ _ _ _) fun _ ↦ ?_
  refine Avoid.bind (Avoid.forsRecover _ _ _ _) fun key ↦ ?_
  refine Avoid.bind (Avoid.verifyLayers _ _ _ _ _ (shortMessage_root key)) fun value ↦ ?_
  cases value <;> exact Avoid.pure' _

/-- **Every input of the verifier's trace fits**: at most `842` bytes, never `112`. -/
theorem fit_of_mem_trace (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) {x : HashInput} (hx : x ∈ SignatureWitness.trace f pk message signature) :
    Fit x :=
  Avoid.verify pk message signature f x hx

end leanSphincs.QuantumGame.Qrom.Assembly
