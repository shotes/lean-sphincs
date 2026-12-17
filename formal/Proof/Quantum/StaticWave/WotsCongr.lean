module

public import Proof.Quantum.Selection.Qrom
public import Proof.Scheme.Bytes

@[expose] public section

/-!
# The queries of the key-message derivations

What an active WOTS+C key signs (`SignatureWitness.keyMessageValue`: the FORS key or the root of
the tree below) is computed (`Seeded.keyMessage`) by tweakable hashes `P ‖ ADRS ‖ payload` with a
payload of `n k` bytes (`k ≤ 40`) and an address that is never a WOTS+C encoding address, and by SHAKE
derivations of `n + 54` bytes. `within_keyMessage` is this fact for any property `Q` of these
inputs (the analogue of `Selection.Within.keyMessage`).

* `Off`: short, not `66` bytes (never an encoding trial), not `112` bytes (never a PRF_msg input).
  So `Selection.WotsGood` is the same under two Keccak-256 tables agreeing off the `112`-byte inputs
  (`wotsGood_congr`): the PRF_msg replacement `Private.withBases` of the private game does not change
  it.
* `Clear`: `Off`, and either one block or with an address prefix `P ‖ ADRS` that no encoding trial
  has. The permutation-level structure of `WotsSponge` uses it.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.Wots

open leanSphincs.Quantum.Selection leanSphincs.Concrete leanSphincs.Security

variable [Params] [ShakeTable]

/-! ### The generic chain -/

section Chain

variable {Q : HashInput → Prop} [DecidablePred Q]
  (hth : ∀ (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) (k : ℕ),
    payload.length = hashBytes * k → k ≤ numChains →
      (∀ lay tree leaf, domain ≠ .encoding lay tree leaf) →
      Q (tweakableHashInput parameter domain payload))
  (hkg : ∀ (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed),
    Q (keygenHashInput parameter domain seed))
include hth hkg

omit [ShakeTable] in
theorem within_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (k : Nat) (hk : payload.length = hashBytes * k) (hkv : k ≤ numChains)
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    Within Q (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  exact Within.bind (Within.query (hth parameter domain payload k hk hkv hd))
    (fun _ => Within.pure' _)

theorem within_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    Within Q (leanSphincs.deriveSecrets read parameter domain seed :
      OracleComp HashSpec ShakeOutput) := by
  rw [deriveSecrets_table, tableQuery, map_eq_bind_pure_comp, bind_assoc]
  refine Within.bind (Within.query (hkg parameter domain seed)) (fun _ => ?_)
  rw [pure_bind]
  exact Within.pure' _

omit [ShakeTable] in
theorem within_chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Within Q (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, value => Within.pure' _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine Within.bind (within_chainWalk parameter lay tree leaf chainIdx start steps value) ?_
      intro previous
      split
      · exact within_tweakableHash hth hkg _ _ _ 1 (by rw [Short.bytes16_length, Nat.mul_one])
          one_le_numChains (fun _ _ _ h => by cases h)
      · exact Within.pure' _

omit [ShakeTable] in
theorem within_leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Within Q (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  within_tweakableHash hth hkg _ _ _ numChains (Short.leafPayload_length _) le_rfl
    (fun _ _ _ h => by cases h)

omit [ShakeTable] in
theorem within_node (parameter : PublicParameter) (domain : HashDomain) (left right : Digest)
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    Within Q (Concrete.tweakableHash parameter domain (nodePayload left right) :
      OracleComp HashSpec Digest) :=
  within_tweakableHash hth hkg _ _ _ 2 (by rw [Short.nodePayload_length, Nat.mul_comm])
    two_le_numChains hd

section Seeded

open leanSphincs.Seeded

theorem within_oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Within Q (oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Within.bind (Within.bind (within_deriveSecrets hth hkg _ _ _ _) (fun _ => Within.pure' _))
    (fun _ => Within.sequenceFin _ fun _ => within_chainWalk hth hkg _ _ _ _ _ _ _ _)

theorem within_treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Within Q (treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest)
  | 0, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Within.bind (within_oneTimePublicKey hth hkg _ _ _ _ _)
        (fun _ => within_leafHash hth hkg _ _ _ _ _)
  | level + 1, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Within.bind (within_treeNode parameter lay tree seed level _) (fun _ =>
        Within.bind (within_treeNode parameter lay tree seed level _) (fun _ =>
          within_node hth hkg _ _ _ _ (fun _ _ _ h => by cases h)))

theorem within_surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    Within Q (surrogates parameter seed lay : OracleComp HashSpec (Nat → Digest)) := by
  unfold leanSphincs.Seeded.surrogates
  split
  · exact Within.bind (within_deriveSecrets hth hkg _ _ _ _) (fun _ => Within.pure' _)
  · exact Within.pure' _

omit [ShakeTable] in
theorem within_spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : Nat → Digest) (keptRoot : Digest) :
    ∀ steps, Within Q (spineNode parameter lay tree sibling keptRoot steps :
      OracleComp HashSpec Digest)
  | 0 => by
      rw [leanSphincs.Seeded.spineNode]
      exact Within.pure' _
  | steps + 1 => by
      rw [leanSphincs.Seeded.spineNode]
      exact Within.bind (within_spineNode parameter lay tree sibling keptRoot steps)
        (fun _ => within_node hth hkg _ _ _ _ (fun _ _ _ h => by cases h))

theorem within_treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Within Q (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) :=
  Within.bind (within_surrogates hth hkg _ _ _) (fun _ =>
    Within.bind (within_treeNode hth hkg _ _ _ _ _ _) (fun _ =>
      within_spineNode hth hkg _ _ _ _ _ _))

omit [ShakeTable] in
theorem within_forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) :
    ∀ level node, Within Q (forsNode parameter index κ secrets level node :
      OracleComp HashSpec Digest)
  | 0, node => by
      rw [leanSphincs.Seeded.forsNode]
      exact within_tweakableHash hth hkg _ _ _ 1 (by rw [Short.bytes16_length, Nat.mul_one])
        one_le_numChains (fun _ _ _ h => by cases h)
  | level + 1, node => by
      rw [leanSphincs.Seeded.forsNode]
      refine Within.bind (within_forsNode parameter index κ secrets level _) (fun _ =>
        Within.bind (within_forsNode parameter index κ secrets level _) (fun _ => ?_))
      split
      · exact within_node hth hkg _ _ _ _ (fun _ _ _ h => by cases h)
      · exact Within.pure' _

theorem within_forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    Within Q (forsKey parameter index seed : OracleComp HashSpec ForsKey) := by
  unfold leanSphincs.Seeded.forsKey leanSphincs.Seeded.forsRoot leanSphincs.Seeded.forsSecrets
  exact Within.bind (Within.sequenceFin _ fun κ =>
      Within.bind (Within.bind (within_deriveSecrets hth hkg _ _ _ _)
        (fun _ => Within.pure' _)) (fun _ => within_forsNode hth hkg _ _ _ _ _ _))
    (fun _ => within_tweakableHash hth hkg _ _ _ forsTrees (Short.rootsPayload_length _)
      Params.forsTrees_le (fun _ _ _ h => by cases h))

/-- **The key-message derivations query only inputs with the property `Q`.** -/
theorem within_keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) :
    Within Q (keyMessage parameter seed lay tree leaf : OracleComp HashSpec HashInput) := by
  unfold leanSphincs.Seeded.keyMessage
  split
  · exact Within.bind (within_treeRoot hth hkg _ _ _ _) (fun _ => Within.pure' _)
  · exact Within.bind (within_forsKey hth hkg _ _ _) (fun _ => Within.pure' _)

end Seeded

end Chain

/-! ### Off the PRF inputs -/

/-- A query of the key-message derivations: short, not an encoding trial, not `112` bytes. -/
def Off (input : HashInput) : Prop := Clean input ∧ input.length ≠ 112

instance : DecidablePred Off := fun input =>
  inferInstanceAs (Decidable (Clean input ∧ input.length ≠ 112))

omit [ShakeTable] in
theorem off_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (k : ℕ) (hk : payload.length = hashBytes * k) (hkv : k ≤ numChains) :
    Off (tweakableHashInput parameter domain payload) := by
  have hn := hashBytes_eq
  have := Nat.mul_le_mul_left hashBytes hkv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Short.IsShort, Short.bound, Short.tweakableHashInput_length]
    omega
  · rw [Short.tweakableHashInput_length, encLength, hk, hn]
    omega
  · rw [Short.tweakableHashInput_length, hk, hn]
    omega

omit [ShakeTable] in
theorem off_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : Off (keygenHashInput parameter domain seed) := by
  have := Short.bound_ge; have := hashBytes_eq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Short.IsShort, Short.keygenHashInput_length]
    omega
  · rw [Short.keygenHashInput_length, encLength]
    omega
  · rw [Short.keygenHashInput_length]
    omega

/-- What a key signs depends on the table only at short, non-trial, non-`112`-byte inputs. -/
theorem keyMessageValue_congr_off {f f' : QueryImpl HashSpec Id} (parameter : PublicParameter)
    (seed : MasterSeed) (key : OtsKey) (hf : ∀ input, Off input → f input = f' input) :
    SignatureWitness.keyMessageValue f parameter seed key =
      SignatureWitness.keyMessageValue f' parameter seed key :=
  (within_keyMessage (fun p d pl k hk hkv _ ↦ off_tweakableHashInput p d pl k hk hkv)
    off_keygenHashInput parameter seed key.1 key.2.1 key.2.2).eval_congr hf

/-- **WOTS+C goodness ignores the `112`-byte inputs**: two Keccak-256 tables agreeing on every
input of another length have the same good WOTS+C keys. -/
theorem wotsGood_congr {f f' : QueryImpl HashSpec Id} (parameter : PublicParameter)
    (seed : MasterSeed) (hf : ∀ input : HashInput, input.length ≠ 112 → f input = f' input) :
    WotsGood f parameter seed ↔ WotsGood f' parameter seed := by
  rw [wotsGood_iff, wotsGood_iff]
  refine forall₂_congr fun key _ => ?_
  rw [keyMessageValue_congr_off parameter seed key fun x hx => hf x hx.2]
  refine keyGood_congr f parameter key.1 key.2.1 key.2.2 _ (f' := f') fun c _ => hf _ ?_
  have hl := trial_length parameter key.1 key.2.1 key.2.2
    (keyMessageValue_length f' parameter seed key) c
  rw [encLength_eq] at hl
  change (trial parameter key.1 key.2.1 key.2.2 _ c).length ≠ 112
  rw [hl]
  decide

/-! ### Clear of the encoding trials -/

/-- The address prefix `P ‖ ADRS` of an encoding trial. -/
def encPrefix (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    HashInput :=
  bytesLE hashBytes parameter ++ tweakBytes (.encoding lay tree leaf)

/-- A query of the key-message derivations, against the trials: `Off`, and one block or not
starting with the address prefix of an encoding trial. -/
def Clear (input : HashInput) : Prop :=
  Off input ∧ (input.length < 136 ∨
    ∀ parameter lay tree leaf, input.take (hashBytes + 22) ≠ encPrefix parameter lay tree leaf)

noncomputable instance : DecidablePred Clear := fun _ => Classical.propDecidable _

omit [ShakeTable] in
theorem take_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).take (hashBytes + 22) =
      bytesLE hashBytes parameter ++ tweakBytes domain := by
  have h1 : (bytesLE hashBytes parameter).length = hashBytes := bytesLE_length _ _
  have h2 : (tweakBytes domain).length = 22 := fieldBytes_length _
  rw [tweakableHashInput, List.take_left' (by rw [List.length_append, h1, h2])]

omit [ShakeTable] in
theorem type_ne_encoding (domain : HashDomain) (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    (hashDomainFields domain).type ≠ (hashDomainFields (.encoding lay tree leaf)).type := by
  cases domain with
  | encoding l t f => exact absurd rfl (hd l t f)
  | _ => simp only [hashDomainFields, treeFields, instanceFields]; decide

omit [ShakeTable] in
theorem clear_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (k : ℕ) (hk : payload.length = hashBytes * k) (hkv : k ≤ numChains)
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    Clear (tweakableHashInput parameter domain payload) := by
  refine ⟨off_tweakableHashInput parameter domain payload k hk hkv,
    Or.inr fun parameter' lay tree leaf h => ?_⟩
  rw [take_tweakableHashInput, encPrefix] at h
  have h1 := List.append_inj h ((bytesLE_length _ _).trans (bytesLE_length _ _).symm)
  have h2 := fieldBytes_injective h1.2
  exact type_ne_encoding domain hd lay tree leaf (congrArg TweakFields.type h2)

omit [ShakeTable] in
theorem clear_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : Clear (keygenHashInput parameter domain seed) := by
  refine ⟨off_keygenHashInput parameter domain seed, Or.inl ?_⟩
  rw [Short.keygenHashInput_length, hashBytes_eq]
  decide

/-- **The key-message derivations query only `Clear` inputs.** -/
theorem within_keyMessage_clear (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) :
    Within Clear (leanSphincs.Seeded.keyMessage parameter seed lay tree leaf :
      OracleComp HashSpec HashInput) :=
  within_keyMessage clear_tweakableHashInput clear_keygenHashInput parameter seed lay tree leaf

end leanSphincs.QuantumGame.StaticWave.Wots

end
