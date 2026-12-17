module

public import Proof.Qrom.Assembly.JudgeTree

@[expose] public section

/-! # The whole verifier, read top-down against the reference labels

`verify_agree`: an accepted verification at the public key whose root is the label of the top
root, every read of its trace held, is a hit of `BadH`, or every read of its trace answers as the
reference function `fG`. The walk goes down the layers (`layer_td`): the fold of a layer reaches the
label of its root, so its leaf is the label of the key's leaf position (`tree_td`); the key is retained
(`ots_active`) and signs its reference message (`ots_td`), which is the label of the root below or of
the FORS key (`hmsgS`, `hmsg0`); at the bottom the FORS key is read top-down (`fors_td`). The digest
read lies off the honest cells.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment SignatureWitness

variable [Params] [ShakeTable]

variable {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest} {fts : ForsSecrets}
  {sur : Fin maxLayerHeight → Digest} {v : Act → DigestResponse} {M : Type}
  {hard : Address → Prop} {tr : List HashInput} {root : Digest} {S : KeptDisclosures}
  {ex : Address → Prop} {sel : SelMem} {static : Address → Prop} {P : PublicParameter}

/-- The root position of a layer's tree. -/
noncomputable abbrev rootPos (lay : Layer) (tree : TreeIndex) : Position :=
  tPos lay tree (layerHeight lay) 0

/-- A recovered leaf answering the label of a leaf position with a reference entry is a hit, or
the key is retained. -/
theorem ots_active (s : RomReg Address DigestResponse M) (fA : QueryImpl HashSpec Id)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (msg : HashInput) (counter : Counter)
    (values : ChainIndex → Digest) (hab : AB sur (.leaf lay tree leaf))
    (hleaf : evalWithAnswerFn fA (otsLeaf P lay tree leaf msg counter values) =
      some (lbl sur v (.leaf lay tree leaf)))
    (hheld : ∀ x ∈ queriedInputs fA (otsLeaf P lay tree leaf msg counter values), Held tr s fA x) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨ KeyActive lay tree leaf := by
  cases henc : evalWithAnswerFn fA (encode P lay tree leaf msg counter :
      OracleComp HashSpec (Option Encoding)) with
  | none =>
    simp only [otsLeaf, evalWithAnswerFn_bind, henc] at hleaf
    cases hleaf
  | some enc =>
  let endpoints := fun i ↦ evalWithAnswerFn fA (recoverChain P lay tree leaf i (enc i) (values i))
  have heval : evalWithAnswerFn fA (leafHash P lay tree leaf endpoints) =
      lbl sur v (.leaf lay tree leaf) := by
    simpa only [otsLeaf, evalWithAnswerFn_bind, henc, Completeness.eval_sequenceFin,
      evalWithAnswerFn_pure, Option.some.injEq, endpoints] using hleaf
  obtain ⟨-, hl, -, y, hy, hfy⟩ :=
    hheld _ (Wots.otsLeaf_leaf_query_mem fA P lay tree leaf msg counter values enc henc)
  rw [leafHash, Completeness.eval_tweakableHash, hfy] at heval
  have hplen : (leafPayload endpoints).length ≠ 2 * hashBytes + 38 := by
    rw [leafPayload, flatMap_digests_length, List.length_ofFn, numChains_eq, hashBytes_eq]; omega
  rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
      (static := static) (ots := ots) (fts := fts) s (.leaf lay tree leaf) _ hplen hl hy heval hab with
    hbad | ⟨ht, -, -⟩
  · exact Or.inl hbad
  · exact Or.inr ht

theorem layerUp_ne_top {k : ℕ} (hk : k + 1 < numLayers) : (layerUp k).val ≠ 0 := by
  simp only [layerUp]; omega

theorem layerUp_succ_below {k : ℕ} (hk : k + 1 < numLayers) :
    (⟨(layerUp (k + 1)).val + 1, by simp only [layerUp]; omega⟩ : Layer) = layerUp k := by
  apply Fin.ext; simp only [layerUp]; omega

/-- The root of a retained lower tree is retained. -/
theorem active_rootPos_lower {lay : Layer} (hlay : lay.val ≠ 0) {tree : TreeIndex}
    (htree : TreeActive lay tree) : AB sur (rootPos lay tree) := by
  have hmax := layerHeight_le lay
  left
  rw [rootPos, tPos, dite_eq_left ⟨hmax, Nat.two_pow_pos _⟩]
  exact treePosition_active_below lay tree htree _ _
    (le_of_eq (Completeness.keptHeight_of_ne_top lay hlay).symm) _ (by simp) (by simp)

/-- The root of the top tree is retained. -/
theorem active_rootPos_top : AB sur (rootPos topLayer rootTree) := by
  have hmax := layerHeight_le topLayer
  left
  have hs := spinePosition_active (layerHeight topLayer) (Completeness.keptHeight_le topLayer) hmax
  rw [rootPos, tPos, dite_eq_left ⟨hmax, Nat.two_pow_pos _⟩]
  have he : (⟨0, Nat.two_pow_pos _⟩ : LeafIndex) = ⟨spineIndex (layerHeight topLayer),
      (spineIndex_range _ (Completeness.keptHeight_le topLayer) hmax).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩ := Fin.ext (by simp [spineIndex])
  rw [he]
  exact hs

theorem rootPayload_injective {a b : Digest} (h : rootPayload a = rootPayload b) : a = b :=
  bytesLE_injective h

/-- **One layer, top-down.** -/
theorem layer_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (pk : PublicKey) (m : Message) (σ : Signature)
    (hW : JWorld pk.parameter ots fts sur v hard tr s fG G)
    (hacc : evalWithAnswerFn fA (Concrete.verify pk m σ : OracleComp HashSpec Bool) = true)
    (msgOf : OtsKey → HashInput) (hmK : ∀ K, (msgOf K).length = hashBytes)
    (hsel : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex), KeyActive lay tree leaf →
      sel (lay, tree, leaf) = honestSel pk.parameter fG (lay, tree, leaf) (msgOf (lay, tree, leaf)))
    (hCh : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
      (i : ChainIndex) (j : ChainStep),
      hard (cell pk.parameter ots fts sur ⟨.chain lay tree leaf i j, hKA⟩ v) →
        ∃ pr, ReferenceChoice.selection fG pk.parameter lay tree leaf (msgOf (lay, tree, leaf)) =
          some pr ∧ (pr.2 i).val ≤ j.val)
    (hcohit : ∀ x ∈ tr, static (address x) → ∀ y, unionH s (address x) = some y →
      y ∉ encTgt pk.parameter sel (address x))
    (hheld : ∀ x ∈ trace fA pk m σ, Held tr s fA x)
    (k : ℕ) (hk : k < numLayers) (lower : HashInput)
    (hmsgK : KeyActive (layerUp k) (treeIndexAt (verificationIndex fA pk m σ) (layerUp k))
      (leafIndexAt (verificationIndex fA pk m σ) (layerUp k)) →
      msgOf (keyAt (verificationIndex fA pk m σ) (layerUp k)) = lower)
    (hS : walkFold fA pk.parameter (verificationIndex fA pk m σ) σ (verificationFors fA pk m σ) k =
      lbl sur v (rootPos (layerUp k) (treeIndexAt (verificationIndex fA pk m σ) (layerUp k))))
    (hab : AB sur (rootPos (layerUp k) (treeIndexAt (verificationIndex fA pk m σ) (layerUp k)))) :
    s ∈ BadH pk.parameter ots fts sur v root S ex sel hard static ∨
      (verificationMessage fA pk m σ k = lower ∧
        KeyActive (layerUp k) (treeIndexAt (verificationIndex fA pk m σ) (layerUp k))
          (leafIndexAt (verificationIndex fA pk m σ) (layerUp k)) ∧
        (∀ x ∈ queriedInputs fA (otsLeaf pk.parameter (layerUp k)
          (treeIndexAt (verificationIndex fA pk m σ) (layerUp k))
          (leafIndexAt (verificationIndex fA pk m σ) (layerUp k))
          (verificationMessage fA pk m σ k)
          (σ.layers (layerUp k)).counter (σ.layers (layerUp k)).chainValues), fA x = fG x) ∧
        ∀ x ∈ queriedInputs fA (treeFold pk.parameter (layerUp k)
          (treeIndexAt (verificationIndex fA pk m σ) (layerUp k))
          (leafIndexAt (verificationIndex fA pk m σ) (layerUp k))
          (signaturePath σ (layerUp k)) (layerHeight (layerUp k))
          ((layerLeaf fA pk.parameter (verificationIndex fA pk m σ) σ (layerUp k)
            (verificationMessage fA pk m σ k)).getD 0)), fA x = fG x) := by
  by_cases hb : s ∈ BadH pk.parameter ots fts sur v root S ex sel hard static
  · exact Or.inl hb
  right
  set index := verificationIndex fA pk m σ
  set lay := layerUp k
  set tree := treeIndexAt index lay
  set leaf := leafIndexAt index lay
  obtain ⟨⟨value, hvalue⟩, hrunO, hrunT⟩ := (verified_layers fA pk m σ hacc).2 k hk
  have hfold : evalWithAnswerFn fA (treeFold pk.parameter lay tree leaf (signaturePath σ lay)
      (layerHeight lay) value) = lbl sur v (rootPos lay tree) := by
    rw [← hS]
    simp only [walkFold, layerFold]
    change _ = evalWithAnswerFn fA (treeFold pk.parameter lay tree leaf (signaturePath σ lay)
      (layerHeight lay) ((layerLeaf fA pk.parameter index σ lay
        (walkMessage fA pk.parameter index σ (verificationFors fA pk m σ) k)).getD 0))
    rw [show walkMessage fA pk.parameter index σ (verificationFors fA pk m σ) k =
      verificationMessage fA pk m σ k from rfl, hvalue, Option.getD_some]
  rw [hvalue, Option.getD_some] at hrunT
  have hT := (tree_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG G
    hW lay tree leaf (Completeness.leafIndexAt_lt index lay) (signaturePath σ lay) value hfold hab
    fun x hx ↦ hheld x (hrunT x hx)).resolve_left hb
  obtain ⟨hv, habL, hagT⟩ := hT
  have hO : evalWithAnswerFn fA (otsLeaf pk.parameter lay tree leaf (verificationMessage fA pk m σ k)
      (σ.layers lay).counter (σ.layers lay).chainValues) = some (lbl sur v (.leaf lay tree leaf)) := by
    rw [← hv]; exact hvalue
  have hKA := (ots_active (root := root) (S := S) (ex := ex) (sel := sel) (static := static)
    (hard := hard) (ots := ots) (fts := fts) s fA lay tree leaf _ _ _ habL hO
    fun x hx ↦ hheld x (hrunO x hx)).resolve_left hb
  have hrp : ∀ d : Digest, (rootPayload d).length = hashBytes := fun d ↦ by
    unfold rootPayload; erw [bytesLE_length]
  have hlenM : (verificationMessage fA pk m σ k).length = hashBytes := by
    cases k <;> exact hrp _
  have hOT := (ots_td (root := root) (S := S) (ex := ex) (static := static) s fA fG G hW lay tree
    leaf hKA _ hlenM _ _ (msgOf (lay, tree, leaf)) (hmK _) (hsel _ _ _ hKA) (hCh lay tree leaf hKA)
    hcohit hO fun x hx ↦ hheld x (hrunO x hx)).resolve_left hb
  refine ⟨hOT.1.trans (hmsgK hKA), hKA, hOT.2, ?_⟩
  rw [hvalue, Option.getD_some]
  exact hagT

/-- The verifier's reads of the walk lie in some layer's leaf recovery or fold. -/
theorem mem_walk (fA : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index)
    (σ : Signature) (key : ForsKey) :
    ∀ n k, k + n = numLayers → ∀ x ∈ queriedInputs fA (verifyLayers parameter index σ n
      (walkMessage fA parameter index σ key k) : OracleComp HashSpec (Option Digest)),
      ∃ j, k ≤ j ∧ j < numLayers ∧
        (x ∈ queriedInputs fA (otsLeaf parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (walkMessage fA parameter index σ key j)
          (σ.layers (layerUp j)).counter (σ.layers (layerUp j)).chainValues) ∨
        x ∈ queriedInputs fA (treeFold parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (signaturePath σ (layerUp j)) (layerHeight (layerUp j))
          ((layerLeaf fA parameter index σ (layerUp j) (walkMessage fA parameter index σ key j)).getD
            0))) := by
  intro n
  induction n with
  | zero => intro k _ x hx; simp [verifyLayers] at hx
  | succ n ih =>
    intro k hkn x hx
    have hn : n < numLayers := by omega
    have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
      apply Fin.ext; simp only [layerUp]; omega
    rw [verifyLayers, dite_eq_left hn, hlay, queriedInputs_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨k, le_rfl, by omega, Or.inl hx⟩
    · cases hleaf : layerLeaf fA parameter index σ (layerUp k) (walkMessage fA parameter index σ key k)
        with
      | none =>
        have hleaf' := hleaf
        simp only [layerLeaf] at hleaf'
        rw [hleaf'] at hx
        simp at hx
      | some value =>
        have hleaf' := hleaf
        simp only [layerLeaf] at hleaf'
        rw [hleaf'] at hx
        dsimp only at hx
        rw [queriedInputs_bind, List.mem_append] at hx
        rcases hx with hx | hx
        · refine ⟨k, le_rfl, by omega, Or.inr ?_⟩
          rw [hleaf, Option.getD_some]
          exact hx
        · by_cases hzero : n = 0
          · simp [hzero] at hx
          · rw [ite_eq_right hzero] at hx
            have hmsg : rootPayload (evalWithAnswerFn fA (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath σ (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest)) =
                walkMessage fA parameter index σ key (k + 1) := by
              rw [walkMessage_succ]
              simp only [walkFold, layerFold, hleaf, Option.getD_some]
            rw [hmsg] at hx
            obtain ⟨j, hj1, hj2, hj⟩ := ih (k + 1) (by omega) x hx
            exact ⟨j, by omega, hj2, hj⟩

theorem mem_messageDigest (fA : QueryImpl HashSpec Id) (parameter : PublicParameter) (r : Digest)
    (m : Message) (R : Randomness) {x : HashInput}
    (hx : x ∈ queriedInputs fA (messageDigest parameter r m R : OracleComp HashSpec MessageDigest)) :
    x = messageDigestInput parameter r m R := by
  unfold messageDigest at hx
  rw [queriedInputs_bind, List.mem_append, queriedInputs_pure] at hx
  rcases hx with hx | hx
  · obtain ⟨_, hx⟩ := mem_seqFin fA _ hx
    unfold messageDigestCall at hx
    simp only [oracleHash, HasQuery.query] at hx
    rw [← bind_pure (liftM _), queriedInputs_query_bind, queriedInputs_pure] at hx
    exact List.mem_singleton.mp hx
  · exact absurd hx List.not_mem_nil

/-- **The whole verifier, top-down.** An accepted verification at a public key whose root is the
label of the top root, with every read of its trace held, is a hit of `BadH`, or every read of its
trace answers as `fG`. -/
theorem verify_agree (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (pk : PublicKey) (m : Message) (σ : Signature)
    (hW : JWorld pk.parameter ots fts sur v hard (trace fA pk m σ) s fG G)
    (hacc : evalWithAnswerFn fA (Concrete.verify pk m σ : OracleComp HashSpec Bool) = true)
    (hroot : pk.root = lbl sur v (rootPos topLayer rootTree))
    (msgOf : OtsKey → HashInput) (hmK : ∀ K, (msgOf K).length = hashBytes)
    (hsel : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex), KeyActive lay tree leaf →
      sel (lay, tree, leaf) = honestSel pk.parameter fG (lay, tree, leaf) (msgOf (lay, tree, leaf)))
    (hCh : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
      (i : ChainIndex) (j : ChainStep),
      hard (cell pk.parameter ots fts sur ⟨.chain lay tree leaf i j, hKA⟩ v) →
        ∃ pr, ReferenceChoice.selection fG pk.parameter lay tree leaf (msgOf (lay, tree, leaf)) =
          some pr ∧ (pr.2 i).val ≤ j.val)
    (hmsg0 : KeyActive (layerUp 0) (treeIndexAt (verificationIndex fA pk m σ) (layerUp 0))
      (leafIndexAt (verificationIndex fA pk m σ) (layerUp 0)) →
      msgOf (keyAt (verificationIndex fA pk m σ) (layerUp 0)) =
        rootPayload (lbl sur v (.froots (verificationIndex fA pk m σ))))
    (hmsgS : ∀ k (_ : k + 1 < numLayers),
      KeyActive (layerUp (k + 1)) (treeIndexAt (verificationIndex fA pk m σ) (layerUp (k + 1)))
        (leafIndexAt (verificationIndex fA pk m σ) (layerUp (k + 1))) →
      msgOf (keyAt (verificationIndex fA pk m σ) (layerUp (k + 1))) =
        rootPayload (lbl sur v (rootPos (layerUp k)
          (treeIndexAt (verificationIndex fA pk m σ) (layerUp k)))))
    (hcohit : ∀ x ∈ trace fA pk m σ, static (address x) → ∀ y, unionH s (address x) = some y →
      y ∉ encTgt pk.parameter sel (address x))
    (hheld : ∀ x ∈ trace fA pk m σ, Held (trace fA pk m σ) s fA x) :
    s ∈ BadH pk.parameter ots fts sur v root S ex sel hard static ∨
      ∀ x ∈ trace fA pk m σ, fA x = fG x := by
  by_cases hb : s ∈ BadH pk.parameter ots fts sur v root S ex sel hard static
  · exact Or.inl hb
  right
  set index := verificationIndex fA pk m σ with hindex
  have hL := fun k hk lower hmsgK hS hab ↦ (layer_td (root := root) (S := S) (ex := ex)
    (static := static) s fA fG G pk m σ hW hacc msgOf hmK hsel hCh hcohit hheld k hk lower hmsgK hS
    hab).resolve_left hb
  -- the layers and the FORS key, top-down
  have hdown : ∀ k, k < numLayers →
      walkFold fA pk.parameter index σ (verificationFors fA pk m σ) k =
        lbl sur v (rootPos (layerUp k) (treeIndexAt index (layerUp k))) →
      AB sur (rootPos (layerUp k) (treeIndexAt index (layerUp k))) →
      (∀ j, j ≤ k →
        (∀ x ∈ queriedInputs fA (otsLeaf pk.parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (verificationMessage fA pk m σ j)
          (σ.layers (layerUp j)).counter (σ.layers (layerUp j)).chainValues), fA x = fG x) ∧
        ∀ x ∈ queriedInputs fA (treeFold pk.parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (signaturePath σ (layerUp j)) (layerHeight (layerUp j))
          ((layerLeaf fA pk.parameter index σ (layerUp j) (verificationMessage fA pk m σ j)).getD 0)),
          fA x = fG x) ∧
      ∀ x ∈ queriedInputs fA (forsRecover pk.parameter index
        (digestLeaves (verificationDigest fA pk m σ)) σ.fors), fA x = fG x := by
    intro k
    induction k with
    | zero =>
      intro hk hS hab
      obtain ⟨hmsg, -, hO, hT⟩ := hL 0 hk _ hmsg0 hS hab
      have hfk : verificationFors fA pk m σ = lbl sur v (.froots index) :=
        rootPayload_injective hmsg
      have hF := (fors_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG
        G hW index _ σ.fors hfk fun x hx ↦ hheld x ?_).resolve_left hb
      · refine ⟨fun j hj ↦ ?_, hF⟩
        obtain rfl : j = 0 := by omega
        exact ⟨hO, hT⟩
      · unfold trace
        rw [verify_eq_layers, queriedInputs_bind, List.mem_append]
        refine Or.inr ?_
        rw [queriedInputs_bind, List.mem_append]
        exact Or.inl hx
    | succ k ih =>
      intro hk hS hab
      obtain ⟨hmsg, hKA, hO, hT⟩ := hL (k + 1) hk _ (hmsgS k hk) hS hab
      have hfold : walkFold fA pk.parameter index σ (verificationFors fA pk m σ) k =
          lbl sur v (rootPos (layerUp k) (treeIndexAt index (layerUp k))) :=
        rootPayload_injective ((walkMessage_succ _ _ _ _ _ k).symm.trans hmsg)
      have htree : TreeActive (layerUp k) (treeIndexAt index (layerUp k)) := by
        have h := treeActive_child _ _ _ hKA (by simp only [layerUp]; omega)
        rwa [Completeness.childTree_path_above index _ (by simp only [layerUp]; omega), layerUp_succ_below hk]
          at h
      obtain ⟨hlow, hF⟩ := ih (by omega) hfold (active_rootPos_lower (layerUp_ne_top hk) htree)
      refine ⟨fun j hj ↦ ?_, hF⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj' | rfl
      · exact hlow j (by omega)
      · exact ⟨hO, hT⟩
  have htop : layerUp (numLayers - 1) = topLayer := layerUp_top
  have hroot' : walkFold fA pk.parameter index σ (verificationFors fA pk m σ) (numLayers - 1) =
      lbl sur v (rootPos (layerUp (numLayers - 1)) (treeIndexAt index (layerUp (numLayers - 1)))) := by
    rw [(verified_layers fA pk m σ hacc).1, hroot, htop, Completeness.treeIndexAt_top]
  have hab' : AB sur (rootPos (layerUp (numLayers - 1)) (treeIndexAt index (layerUp (numLayers - 1)))) := by
    rw [htop, Completeness.treeIndexAt_top]
    exact active_rootPos_top
  obtain ⟨hlayers, hfors⟩ := hdown (numLayers - 1) (by have := Params.numLayers_pos; omega) hroot' hab'
  -- every read of the trace
  intro x hx
  have hx' := hx
  unfold trace at hx'
  rw [verify_eq_layers, queriedInputs_bind, List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · have he := mem_messageDigest fA _ _ _ _ hx'
    obtain ⟨hm, hl, h128, -⟩ := hheld x hx
    refine agree_of_held hW (hheld x hx) fun t ht ↦ absurd ht.symm ?_
    have hlen := messageDigestInput_length' pk.parameter pk.root m σ.randomness
    rw [← he] at hlen
    have := hashBytes_eq
    exact cell_ne_address hl (fun k ↦ by omega) t v
  rw [queriedInputs_bind, List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · exact hfors x hx'
  rw [queriedInputs_bind, List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · have hw : evalWithAnswerFn fA (forsRecover pk.parameter
        (digestIndex (evalWithAnswerFn fA (messageDigest pk.parameter pk.root m σ.randomness)))
        (digestLeaves (evalWithAnswerFn fA (messageDigest pk.parameter pk.root m σ.randomness)))
        σ.fors) = verificationFors fA pk m σ := rfl
    rw [hw] at hx'
    obtain ⟨j, -, hj, hj'⟩ := mem_walk fA pk.parameter index σ (verificationFors fA pk m σ)
      numLayers 0 (Nat.zero_add _) x hx'
    rcases hj' with hj' | hj'
    · exact (hlayers j (by omega)).1 x hj'
    · exact (hlayers j (by omega)).2 x hj'
  · split at hx' <;> simp at hx'

end leanSphincs.QuantumGame.Qrom.Assembly

end
