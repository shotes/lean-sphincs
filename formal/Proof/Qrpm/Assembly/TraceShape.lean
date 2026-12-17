module

public import Proof.Qrpm.Assembly.JudgeCasesEvent
public import Proof.Qrom.Assembly.EventTrace

@[expose] public section

/-!
# The verifier's trace is shaped

Every input the typed verifier (`Concrete.verify`) queries, at any Keccak-256, any public key,
message and signature, carries its structural position's payload length whenever it reads as a
tweakable input `P ‖ ADRS ‖ pl` at a structural position with `|pl| ≠ 78` (`traceShaped`):

* a chain step, a WOTS+C public key, a tree node, a FORS leaf, a FORS node and `T_k` are the
  tweakable hashes of the positions `chain`, `leaf`, `node`, `fleaf`, `fnode` and `froots` with
  `1`, `v`, `2`, `1`, `2` and `k` values of 20 bytes (the address names the position,
  `Position.fields_injective`);
* the WOTS+C encoding has type `7`, the type of no structural position;
* the message digest input has `120 = 42 + 78` bytes.
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases.TraceShape

open leanSphincs.Security leanSphincs.Security.Short Concrete OracleComp
open Paths

variable [Params]

/-- An input that, read as a tweakable input at a structural position with a payload of other than
`78` bytes, carries the position's payload length. -/
def Shaped (P : PublicParameter) (x : HashInput) : Prop :=
  ∀ (s : Position) (pl : HashInput), pl.length ≠ 2 * hashBytes + 38 →
    x = tweakableHashInput P s.domain pl → pl.length = 20 * slotCount s

variable [ShakeTable]

/-- Every queried input on every execution is shaped. -/
def Run (P : PublicParameter) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  ∀ f : QueryImpl HashSpec Id, ∀ x ∈ queriedInputs f oa, Shaped P x

variable {P : PublicParameter}

omit [ShakeTable] in
/-- The tweakable input at a structural position's address with the position's payload length. -/
theorem shaped_position (P' : PublicParameter) (s₀ : Position) {d : HashDomain} (hd : s₀.domain = d)
    {q : HashInput} (hq : q.length = 20 * slotCount s₀) : Shaped P (tweakableHashInput P' d q) := by
  intro s pl _ h
  obtain ⟨hf, -, rfl⟩ := tweakableInput_injective h
  subst hd
  cases Position.fields_injective hf
  exact hq

omit [ShakeTable] in
/-- The encoding's address is the address of no structural position. -/
theorem shaped_encoding (P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (q : HashInput) : Shaped P (tweakableHashInput P' (.encoding lay tree leaf) q) := by
  intro s pl _ h
  have ht := congrArg TweakFields.type (tweakableInput_injective h).1
  cases s <;> simp [Position.domain, hashDomainFields, treeFields, instanceFields] at ht

omit [ShakeTable] in
/-- The message digest input has `42 + 78` bytes. -/
theorem shaped_digest (P' : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : Shaped P (messageDigestInput P' root message randomness) := by
  intro s pl hpl h
  have hl := congrArg List.length h
  rw [Security.messageDigestInput_length', Security.tweakableHashInput_length'] at hl
  exact absurd (by omega) hpl

omit [ShakeTable] in
theorem Run.pure' {α : Type} (a : α) : Run P (pure a : OracleComp HashSpec α) := fun f x hx ↦ by
  simp at hx

omit [ShakeTable] in
theorem Run.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Run P oa) (hn : ∀ a, Run P (next a)) : Run P (oa >>= next) := fun f x hx ↦ by
  rw [queriedInputs_bind, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h f x hx
  · exact hn _ f x hx

omit [ShakeTable] in
theorem Run.ite {α : Type} (c : Prop) [Decidable c] {a b : OracleComp HashSpec α}
    (ha : Run P a) (hb : Run P b) : Run P (if c then a else b) := by
  split
  exacts [ha, hb]

omit [ShakeTable] in
theorem Run.dite {α : Type} (c : Prop) [Decidable c] {a : c → OracleComp HashSpec α}
    {b : ¬c → OracleComp HashSpec α} (ha : ∀ h, Run P (a h)) (hb : ∀ h, Run P (b h)) :
    Run P (if h : c then a h else b h) := by
  split
  exacts [ha _, hb _]

omit [ShakeTable] in
theorem Run.query {x : HashInput} (h : Shaped P x) :
    Run P (oracleHash x : OracleComp HashSpec HashOutput) := fun f y hy ↦ by
  simp only [oracleHash, HasQuery.query] at hy
  rw [← bind_pure (liftM _), queriedInputs_query_bind, queriedInputs_pure] at hy
  rw [List.mem_singleton.mp hy]
  exact h

omit [ShakeTable] in
theorem Run.tweakableHash (P' : PublicParameter) (s₀ : Position) {d : HashDomain}
    (hd : s₀.domain = d) {q : HashInput} (hq : q.length = 20 * slotCount s₀) :
    Run P (Concrete.tweakableHash P' d q : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  exact Run.bind (Run.query (shaped_position P' s₀ hd hq)) fun _ ↦ Run.pure' _

omit [ShakeTable] in
theorem Run.sequenceFin {α : Type} {n : Nat} (c : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Run P (c i)) : Run P (Concrete.sequenceFin c) := by
  induction n with
  | zero => exact Run.pure' _
  | succ n ih =>
    rw [Concrete.sequenceFin]
    exact Run.bind (h 0) fun _ ↦ Run.bind (ih _ fun i ↦ h i.succ) fun _ ↦ Run.pure' _

omit [ShakeTable] in
theorem Run.chainWalk (P' : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Run P (Concrete.chainWalk P' lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, _ => Run.pure' _
  | steps + 1, value => by
    rw [Concrete.chainWalk]
    refine Run.bind (Run.chainWalk P' lay tree leaf chainIdx start steps value) fun previous ↦ ?_
    split
    · rename_i hstep
      exact Run.tweakableHash _ (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩) rfl
        (by rw [bytes16_length, hashBytes_eq]; rfl)
    · exact Run.pure' _

omit [ShakeTable] in
theorem Run.encode (P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) :
    Run P (Concrete.encode P' lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  exact Run.bind (Run.query (shaped_encoding _ _ _ _ _)) fun _ ↦ Run.pure' _

omit [ShakeTable] in
theorem Run.leafHash (P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    Run P (Concrete.leafHash P' lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  Run.tweakableHash _ (.leaf lay tree leaf) rfl (by
    rw [leafPayload_length, hashBytes_eq]
    simp [slotCount, Position.children])

omit [ShakeTable] in
theorem Run.otsLeaf (P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) :
    Run P (Concrete.otsLeaf P' lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Run.bind (Run.encode _ _ _ _ _ _) fun encoding ↦ ?_
  cases encoding with
  | none => exact Run.pure' _
  | some encoding =>
    exact Run.bind (Run.sequenceFin _ fun _ ↦ Run.chainWalk _ _ _ _ _ _ _ _)
      fun _ ↦ Run.bind (Run.leafHash _ _ _ _ _) fun _ ↦ Run.pure' _

omit [ShakeTable] in
/-- A tree node above level `levels < h_max` has two children. -/
theorem slotCount_node (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {levels : Nat}
    (hl : levels < maxLayerHeight) :
    slotCount (.node lay tree ⟨levels, hl⟩ ⟨leaf.val / 2 ^ (levels + 1),
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩) = 2 := by
  have hidx : 2 * (leaf.val / 2 ^ (levels + 1)) + 1 < 2 ^ maxLayerHeight := by
    have h1 : leaf.val / 2 ^ (levels + 1) ≤ leaf.val / 2 :=
      Nat.div_le_div_left (Nat.le_self_pow (by omega) 2) (by norm_num)
    have h2 : (2 : Nat) ^ maxLayerHeight = 2 * 2 ^ (maxLayerHeight - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have := leaf.isLt
    omega
  simp only [slotCount, Position.children, hidx, ↓reduceDIte]
  split_ifs <;> rfl

omit [ShakeTable] in
theorem Run.treeFold (P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) :
    ∀ levels, levels ≤ maxLayerHeight → ∀ value,
      Run P (Concrete.treeFold P' lay tree leaf path levels value : OracleComp HashSpec Digest)
  | 0, _, _ => Run.pure' _
  | levels + 1, hl, value => by
    rw [Concrete.treeFold]
    refine Run.bind (Run.treeFold P' lay tree leaf path levels (by omega) value) fun current ↦ ?_
    have hlt : levels < maxLayerHeight := by omega
    have hq : ∀ a b : Digest, (nodePayload a b).length = 20 * slotCount (.node lay tree
        ⟨levels, hlt⟩ ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩) := fun a b ↦ by
      rw [slotCount_node, nodePayload_length, hashBytes_eq]
    exact Run.ite _
      (Run.tweakableHash _ (.node lay tree ⟨levels, hlt⟩ ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩) rfl (hq _ _))
      (Run.tweakableHash _ (.node lay tree ⟨levels, hlt⟩ ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩) rfl (hq _ _))

omit [ShakeTable] in
theorem Run.forsFold (P' : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Run P (Concrete.forsFold P' index κ leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, _ => Run.pure' _
  | levels + 1, value => by
    rw [Concrete.forsFold]
    refine Run.bind (Run.forsFold P' index κ leaf path levels value) fun current ↦ ?_
    refine Run.dite _ (fun hlevel ↦ ?_) fun _ ↦ Run.pure' _
    have hnd : leaf.val / 2 ^ (levels + 1) < 2 ^ (forsHeight - (levels + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel (by omega)]
      exact leaf.isLt
    have hq : ∀ a b : Digest, (nodePayload a b).length = 20 * slotCount
        (.fnode index κ ⟨levels, hlevel⟩ ⟨leaf.val / 2 ^ (levels + 1), hnd⟩) := fun a b ↦ by
      rw [nodePayload_length, hashBytes_eq]
      simp only [slotCount, Position.children]
      split_ifs <;> rfl
    exact Run.ite _
      (Run.tweakableHash _ (.fnode index κ ⟨levels, hlevel⟩ ⟨leaf.val / 2 ^ (levels + 1), hnd⟩)
        rfl (hq _ _))
      (Run.tweakableHash _ (.fnode index κ ⟨levels, hlevel⟩ ⟨leaf.val / 2 ^ (levels + 1), hnd⟩)
        rfl (hq _ _))

omit [ShakeTable] in
theorem Run.forsRecover (P' : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) :
    Run P (Concrete.forsRecover P' index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover Concrete.forsLeafHash Concrete.forsRootsHash
  refine Run.bind (Run.sequenceFin _ fun κ ↦ Run.bind
    (Run.tweakableHash _ (.fleaf index κ (leaves κ)) rfl
      (by rw [bytes16_length, hashBytes_eq]; rfl))
    fun _ ↦ Run.forsFold _ _ _ _ _ _ _) fun _ ↦ ?_
  exact Run.tweakableHash _ (.froots index) rfl (by
    rw [rootsPayload_length, hashBytes_eq]
    simp [slotCount, Position.children])

omit [ShakeTable] in
theorem Run.messageDigest (P' : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Run P (Concrete.messageDigest P' root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest Concrete.messageDigestCall
  exact Run.bind (Run.sequenceFin _ fun _ ↦ Run.query (shaped_digest _ _ _ _)) fun _ ↦ Run.pure' _

omit [ShakeTable] in
theorem Run.verifyLayers (P' : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput),
      Run P (Concrete.verifyLayers P' index signature n message :
        OracleComp HashSpec (Option Digest))
  | 0, _ => Run.pure' _
  | n + 1, message => by
    rw [Concrete.verifyLayers]
    split
    · refine Run.bind (Run.otsLeaf _ _ _ _ _ _ _) fun value ↦ ?_
      cases value with
      | none => exact Run.pure' _
      | some value =>
        refine Run.bind (Run.treeFold _ _ _ _ _ _ (layerHeight_le _) value) fun root ↦ ?_
        split
        · exact Run.pure' _
        · exact Run.verifyLayers P' index signature n _
    · exact Run.pure' _

omit [ShakeTable] in
theorem Run.verify (pk : PublicKey) (message : Message) (signature : Signature) :
    Run P (Concrete.verify pk message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Run.bind (Run.messageDigest _ _ _ _) fun _ ↦ ?_
  refine Run.bind (Run.forsRecover _ _ _ _) fun _ ↦ ?_
  refine Run.bind (Run.verifyLayers _ _ _ _ _) fun value ↦ ?_
  cases value <;> exact Run.pure' _

end TraceShape

open leanSphincs.Security SignatureWitness

variable [Params] [ShakeTable]

/-- **The verifier's trace is shaped**, at every Keccak-256, public key, message and signature. -/
theorem traceShaped (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : TraceShaped pk.parameter (trace f pk message signature) :=
  fun x hx ↦ TraceShape.Run.verify pk message signature f x hx

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
