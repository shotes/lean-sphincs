module

public import Proof.Quantum.StaticWave.WotsSponge

@[expose] public section

/-!
# Permutation calls of the key-message derivations

`Rpm.Cost` counts the permutation calls of the scheme with SHAKE256 as an oracle of its own. Here the
SHAKE256 derivations read the fixed private table (`ShakeTable`), behind one Keccak-256 call of their
`n + 54`-byte input, which costs no more than the SHAKE256 call (`costH_deriveSecrets`). So what a key
signs costs at most `keyMessageCost` calls (`costH_keyMessage`), and its forward program queries at
most that many inputs (`qcount_keyProg`): at most `2^40` for both keys (`keyMessageCost_le`).
-/

open OracleComp OracleSpec Finset

namespace leanSphincs.QuantumGame.StaticWave.Wots

open leanSphincs.Quantum.Selection leanSphincs.Concrete leanSphincs.Security
  leanSphincs.Rpm.Cost leanSphincs.Cost

variable [Params] [ShakeTable]

theorem costH_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (leanSphincs.deriveSecrets read parameter domain seed :
      OracleComp HashSpec ShakeOutput) (shakeCost read) := by
  rw [deriveSecrets_table, tableQuery, map_eq_bind_pure_comp, bind_assoc]
  refine (CostAtMost.oracleHash (spec := HashSpec) (keygenHashInput parameter domain seed)).bind
    (b := 0) (fun _ ↦ ?_) ?_
  · rw [pure_bind]
    exact CostAtMost.pure _ _
  · rw [Short.keygenHashInput_length, shakeCost, shakeCallCost]
    omega

theorem costH_otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) secretsCost := by
  unfold Seeded.otsSecrets
  exact (costH_deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) (by simp [secretsCost])

theorem costH_oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) otsKeyCost := by
  unfold Seeded.oneTimePublicKey
  exact (costH_otsSecrets _ _ _ _ _).bind
    (fun _ ↦ CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.chainWalk _ _ _ _ _ _ _ _)
    (by simp [otsKeyCost, chainsCost])

theorem costH_treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, CostAtMost (spec := HashSpec)
      (Seeded.treeNode parameter lay tree seed level nodeIdx : OracleComp HashSpec Digest)
      (treeNodeCost level)
  | 0, nodeIdx => by
      rw [Seeded.treeNode]
      exact (costH_oneTimePublicKey _ _ _ _ _).bind (fun _ ↦ CostAtMost.leafHash _ _ _ _ _)
        le_rfl
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode]
      exact (costH_treeNode parameter lay tree seed level _).bind (fun _ ↦
        (costH_treeNode parameter lay tree seed level _).bind (fun _ ↦
          CostAtMost.nodeHash _ _ _ _) le_rfl) (by simp [treeNodeCost]; omega)

theorem costH_surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    CostAtMost (spec := HashSpec) (Seeded.surrogates parameter seed lay :
      OracleComp HashSpec (ℕ → Digest)) (surrogatesCost lay) := by
  unfold Seeded.surrogates surrogatesCost
  split
  · exact (costH_deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl
  · exact CostAtMost.pure _ _

theorem costH_treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (Seeded.treeRoot parameter lay tree seed :
      OracleComp HashSpec Digest) (treeRootCost lay) := by
  unfold Seeded.treeRoot
  exact (costH_surrogates _ _ _).bind (fun _ ↦
    (costH_treeNode _ _ _ _ _ _).bind (fun _ ↦ CostAtMost.spineNode _ _ _ _ _ _) le_rfl)
    (by simp only [treeRootCost]; omega)

theorem costH_forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (Seeded.forsSecrets parameter index κ seed :
      OracleComp HashSpec (FLeaf → Digest)) forsSecretsCost := by
  unfold Seeded.forsSecrets
  exact (costH_deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
    (by simp [forsSecretsCost])

theorem costH_forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    CostAtMost (spec := HashSpec) (Seeded.forsKey parameter index seed :
      OracleComp HashSpec ForsKey) forsKeyCost := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ (costH_forsSecrets _ _ _ _).bind
    (fun _ ↦ CostAtMost.forsNode _ _ _ _ _ _) le_rfl).bind
    (fun _ ↦ CostAtMost.forsRootsHash _ _ _) le_rfl

/-- **What a key signs costs at most `keyMessageCost` permutation calls.** -/
theorem costH_keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) :
    CostAtMost (spec := HashSpec) (Seeded.keyMessage parameter seed lay tree leaf :
      OracleComp HashSpec HashInput) (keyMessageCost lay) := by
  unfold Seeded.keyMessage
  split
  · next hbelow =>
    exact (costH_treeRoot _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
      (by simp [keyMessageCost, hbelow])
  · next hbelow =>
    exact (costH_forsKey _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
      (by simp [keyMessageCost, hbelow])

/-- The forward program of what a key signs. -/
def keyProg (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey) :
    Prog Model.KeccakState HashInput :=
  simulateQ hashImpl (Seeded.keyMessage parameter seed key.1 key.2.1 key.2.2 :
    OracleComp HashSpec HashInput)

theorem run_keyProg (σ : Equiv.Perm Model.KeccakState) (parameter : PublicParameter)
    (seed : MasterSeed) (key : OtsKey) :
    run σ (keyProg parameter seed key) =
      SignatureWitness.keyMessageValue (Spec.keccakOf σ) parameter seed key :=
  run_simulate σ _

theorem safe_keyProg (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey) :
    Safe (keyProg parameter seed key) :=
  safe_simulate (within_keyMessage_clear parameter seed key.1 key.2.1 key.2.2)

theorem qcount_keyProg (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey) :
    QCount (keyProg parameter seed key) (keyMessageCost key.1) :=
  qcount_simulate (costH_keyMessage parameter seed key.1 key.2.1 key.2.2)

end leanSphincs.QuantumGame.StaticWave.Wots

end
