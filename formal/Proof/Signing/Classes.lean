module

public import Proof.Signing.Defs

@[expose] public section

/-! The Keccak-256 inputs of the signer's steps, by class, and the classes that do not meet. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost Concrete

variable [Params] {α β : Type}

theorem AllIn.pure (A : Set HashInput) (a : α) : AllIn A (pure a : OracleComp TwoHash α) :=
  isQueryBound_pure _ _ _ _

theorem AllIn.bind {A : Set HashInput} {oa : OracleComp TwoHash α} {f : α → OracleComp TwoHash β}
    (h₁ : AllIn A oa) (h₂ : ∀ a, AllIn A (f a)) : AllIn A (oa >>= f) :=
  isQueryBound_bind (fun _ _ ↦ ()) (fun _ _ _ _ h ↦ ⟨h, h⟩) (fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩) h₁ h₂

/-- A Keccak-256 call on an input of `A`. -/
theorem AllIn.oracleHash {A : Set HashInput} {x : HashInput} (hx : x ∈ A) :
    AllIn A (Concrete.oracleHash x : OracleComp TwoHash HashOutput) := by
  simp only [Concrete.oracleHash, HasQuery.query]
  exact (isQueryBound_query_iff (spec := TwoHash) (.inl x) () _ _).2 hx

/-- A SHAKE256 call makes no Keccak-256 call. -/
theorem AllIn.deriveSecrets (A : Set HashInput) (read : ShakeRead) (P : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    AllIn A (leanSphincs.deriveSecrets read P domain seed : OracleComp TwoHash ShakeOutput) := by
  unfold leanSphincs.deriveSecrets
  simp only [HasQuery.query]
  exact (isQueryBound_query_iff (spec := TwoHash) (.inr _) () _ _).2 trivial

/-- A tweakable hash whose input is in `A`. -/
theorem AllIn.tweakableHash {A : Set HashInput} {P : PublicParameter} {d : HashDomain}
    {payload : HashInput} (h : tweakableHashInput P d payload ∈ A) :
    AllIn A (Concrete.tweakableHash P d payload : OracleComp TwoHash Digest) := by
  unfold Concrete.tweakableHash
  exact (AllIn.oracleHash h).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.sequenceFin {A : Set HashInput} {n : ℕ} (computation : Fin n → OracleComp TwoHash α)
    (h : ∀ i, AllIn A (computation i)) : AllIn A (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact AllIn.pure _ _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact (h 0).bind fun _ ↦ (ih _ fun i ↦ h i.succ).bind fun _ ↦ AllIn.pure _ _

/-! ### The signer's steps -/

/-- A tweakable input outside the encodings, on `k` hash values, is in `tweakClass`. -/
theorem mem_tweakClass (P : PublicParameter) (d : HashDomain) (p : HashInput) (k : ℕ)
    (hd : ∀ lay tree leaf, d ≠ .encoding lay tree leaf) (hp : p.length = hashBytes * k) :
    tweakableHashInput P d p ∈ tweakClass :=
  ⟨P, d, p, k, hd, hp, rfl⟩

/-- A tweakable hash outside the encodings, on `k` hash values. -/
theorem AllIn.tweak (P : PublicParameter) (d : HashDomain) (p : HashInput) (k : ℕ)
    (hd : ∀ lay tree leaf, d ≠ .encoding lay tree leaf) (hp : p.length = hashBytes * k) :
    AllIn tweakClass (Concrete.tweakableHash P d p : OracleComp TwoHash Digest) :=
  AllIn.tweakableHash (mem_tweakClass P d p k hd hp)

theorem AllIn.chainWalk (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : ℕ) :
    ∀ steps value, AllIn tweakClass (Concrete.chainWalk P lay tree leaf chainIdx start steps value :
      OracleComp TwoHash Digest)
  | 0, value => AllIn.pure _ _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine (AllIn.chainWalk P lay tree leaf chainIdx start steps value).bind fun previous ↦ ?_
      split
      · exact AllIn.tweak _ _ _ 1 (by simp) (by rw [Nat.mul_one]; exact bytesLE_length _ _)
      · exact AllIn.pure _ _

theorem AllIn.otsSecrets (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    AllIn tweakClass (Seeded.otsSecrets P lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) := by
  unfold Seeded.otsSecrets
  exact (AllIn.deriveSecrets _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.oneTimePublicKey (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    AllIn tweakClass (Seeded.oneTimePublicKey P lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) := by
  unfold Seeded.oneTimePublicKey
  exact (AllIn.otsSecrets _ _ _ _ _).bind
    fun _ ↦ AllIn.sequenceFin _ fun _ ↦ AllIn.chainWalk _ _ _ _ _ _ _ _

theorem AllIn.leafHash (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    AllIn tweakClass (Concrete.leafHash P lay tree leaf endpoints : OracleComp TwoHash Digest) :=
  AllIn.tweak _ _ _ numChains (by simp) (Security.Short.leafPayload_length endpoints)

/-- A node hash outside the encodings. -/
theorem AllIn.nodeHash (P : PublicParameter) (d : HashDomain) (left right : Digest)
    (hd : ∀ lay tree leaf, d ≠ .encoding lay tree leaf) :
    AllIn tweakClass (Concrete.tweakableHash P d (nodePayload left right) :
      OracleComp TwoHash Digest) :=
  AllIn.tweak _ _ _ 2 hd (by rw [Security.Short.nodePayload_length, Nat.mul_comm])

theorem AllIn.treeNodeHash (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (level nodeIdx : ℕ)
    (left right : Digest) :
    AllIn tweakClass (Concrete.tweakableHash P (.node lay tree level nodeIdx)
      (nodePayload left right) : OracleComp TwoHash Digest) :=
  AllIn.nodeHash _ _ _ _ (by simp)

theorem AllIn.forsNodeHash (P : PublicParameter) (index : Index) (κ : FTree) (level : FLevel)
    (node : FLeaf) (left right : Digest) :
    AllIn tweakClass (Concrete.tweakableHash P (.forsNode index κ level node)
      (nodePayload left right) : OracleComp TwoHash Digest) :=
  AllIn.nodeHash _ _ _ _ (by simp)

theorem AllIn.treeNode (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, AllIn tweakClass
      (Seeded.treeNode P lay tree seed level nodeIdx : OracleComp TwoHash Digest)
  | 0, nodeIdx => by
      rw [Seeded.treeNode]
      exact (AllIn.oneTimePublicKey _ _ _ _ _).bind fun _ ↦ AllIn.leafHash _ _ _ _ _
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode]
      exact (AllIn.treeNode P lay tree seed level _).bind fun _ ↦
        (AllIn.treeNode P lay tree seed level _).bind fun _ ↦
          AllIn.treeNodeHash _ _ _ _ _ _ _

theorem AllIn.treeNodes (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, AllIn tweakClass
      (Seeded.treeNodes P lay tree seed level nodeIdx :
        OracleComp TwoHash (Digest × (ℕ → ℕ → Digest)))
  | 0, nodeIdx => by
      rw [Seeded.treeNodes]
      exact (AllIn.oneTimePublicKey _ _ _ _ _).bind fun _ ↦
        (AllIn.leafHash _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _
  | level + 1, nodeIdx => by
      rw [Seeded.treeNodes]
      exact (AllIn.treeNodes P lay tree seed level _).bind fun _ ↦
        (AllIn.treeNodes P lay tree seed level _).bind fun _ ↦
          (AllIn.treeNodeHash _ _ _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.surrogates (P : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    AllIn tweakClass (Seeded.surrogates P seed lay : OracleComp TwoHash (ℕ → Digest)) := by
  unfold Seeded.surrogates
  split
  · exact (AllIn.deriveSecrets _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _
  · exact AllIn.pure _ _

theorem AllIn.spineNode (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : ℕ → Digest) (keptRoot : Digest) : ∀ steps, AllIn tweakClass
      (Seeded.spineNode P lay tree sibling keptRoot steps : OracleComp TwoHash Digest)
  | 0 => AllIn.pure _ _
  | steps + 1 => by
      rw [Seeded.spineNode]
      exact (AllIn.spineNode P lay tree sibling keptRoot steps).bind
        fun _ ↦ AllIn.treeNodeHash _ _ _ _ _ _ _

theorem AllIn.treeRoot (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    AllIn tweakClass (Seeded.treeRoot P lay tree seed : OracleComp TwoHash Digest) := by
  unfold Seeded.treeRoot
  exact (AllIn.surrogates _ _ _).bind fun _ ↦
    (AllIn.treeNode _ _ _ _ _ _).bind fun _ ↦ AllIn.spineNode _ _ _ _ _ _

theorem AllIn.keygenFromSeed (seed : MasterSeed) :
    AllIn tweakClass (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey)) := by
  unfold Seeded.keygenFromSeed deriveKeys
  exact (AllIn.deriveSecrets _ .keys keyTag .keys seed).bind fun _ ↦
    (AllIn.surrogates _ _ _).bind fun _ ↦ (AllIn.treeNodes _ _ _ _ _ _).bind fun _ ↦
      (AllIn.spineNode _ _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.forsLeafHash (P : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (secret : Digest) :
    AllIn tweakClass (Concrete.forsLeafHash P index κ leaf secret : OracleComp TwoHash Digest) :=
  AllIn.tweak _ _ _ 1 (by simp) (by rw [Nat.mul_one]; exact bytesLE_length _ _)

theorem AllIn.forsSecrets (P : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    AllIn tweakClass (Seeded.forsSecrets P index κ seed : OracleComp TwoHash (FLeaf → Digest)) := by
  unfold Seeded.forsSecrets
  exact (AllIn.deriveSecrets _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.forsNode (P : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) : ∀ level node,
      AllIn tweakClass (Seeded.forsNode P index κ secrets level node : OracleComp TwoHash Digest)
  | 0, node => by
      rw [Seeded.forsNode]
      exact AllIn.forsLeafHash _ _ _ _ _
  | level + 1, node => by
      rw [Seeded.forsNode]
      refine (AllIn.forsNode P index κ secrets level _).bind fun _ ↦
        (AllIn.forsNode P index κ secrets level _).bind fun _ ↦ ?_
      split
      · exact AllIn.forsNodeHash _ _ _ _ _ _ _
      · exact AllIn.pure _ _

theorem AllIn.treeOpen (P : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) :
    AllIn tweakClass (Seeded.treeOpen P index κ leaf seed : OracleComp TwoHash TreeOpening) := by
  unfold Seeded.treeOpen
  exact (AllIn.forsSecrets _ _ _ _).bind fun _ ↦
    (AllIn.sequenceFin _ fun _ ↦ AllIn.forsNode _ _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.forsOpen (P : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) :
    AllIn tweakClass (Seeded.forsOpen P index leaves seed : OracleComp TwoHash (FTree → TreeOpening)) :=
  AllIn.sequenceFin _ fun _ ↦ AllIn.treeOpen _ _ _ _ _

theorem AllIn.forsRootsHash (P : PublicParameter) (index : Index) (roots : FTree → Digest) :
    AllIn tweakClass (Concrete.forsRootsHash P index roots : OracleComp TwoHash ForsKey) :=
  AllIn.tweak _ _ _ forsTrees (by simp) (Security.Short.rootsPayload_length roots)

theorem AllIn.forsKey (P : PublicParameter) (index : Index) (seed : MasterSeed) :
    AllIn tweakClass (Seeded.forsKey P index seed : OracleComp TwoHash ForsKey) := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact (AllIn.sequenceFin _ fun _ ↦ (AllIn.forsSecrets _ _ _ _).bind
    fun _ ↦ AllIn.forsNode _ _ _ _ _ _).bind fun _ ↦ AllIn.forsRootsHash _ _ _

theorem AllIn.keyMessage (P : PublicParameter) (seed : MasterSeed) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    AllIn tweakClass (Seeded.keyMessage P seed lay tree leaf : OracleComp TwoHash HashInput) := by
  unfold Seeded.keyMessage
  split
  · exact (AllIn.treeRoot _ _ _ _).bind fun _ ↦ AllIn.pure _ _
  · exact (AllIn.forsKey _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.otsOpen (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (t : ℕ) (encoding : Encoding) :
    AllIn tweakClass (otsOpen P lay tree leaf seed t encoding) := by
  unfold Signing.otsOpen
  exact (AllIn.otsSecrets _ _ _ _ _).bind fun _ ↦
    (AllIn.sequenceFin _ fun _ ↦ AllIn.chainWalk _ _ _ _ _ _ _ _).bind fun _ ↦ AllIn.pure _ _

theorem AllIn.treePath (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (seed : MasterSeed)
    (leaf : LeafIndex) :
    AllIn tweakClass (Seeded.treePath P lay tree seed leaf :
      OracleComp TwoHash (Fin (layerHeight lay) → Digest)) := by
  unfold Seeded.treePath
  refine (AllIn.surrogates _ _ _).bind fun sibling ↦ AllIn.sequenceFin _ fun level ↦ ?_
  split
  · exact AllIn.treeNode _ _ _ _ _ _
  · exact AllIn.pure _ _

theorem AllIn.layerPath (sk : Seeded.SecretKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    AllIn tweakClass (Seeded.layerPath sk lay tree leaf :
      OracleComp TwoHash (Fin (layerHeight lay) → Digest)) := by
  unfold Seeded.layerPath
  split
  · exact AllIn.pure _ _
  · exact AllIn.treePath _ _ _ _ _

/-! ### The classes -/

/-- A randomizer input is 112 bytes. -/
theorem length_of_mem_randomizerClass {x : HashInput} (hx : x ∈ randomizerClass) :
    x.length = 112 := by
  obtain ⟨prf, P, m, rfl⟩ := hx
  have := hashBytes_eq
  rw [Security.randomizerHashInput_length]
  omega

/-- A digest input is 120 bytes. -/
theorem length_of_mem_digestClass {x : HashInput} (hx : x ∈ digestClass) : x.length = 120 := by
  obtain ⟨P, root, m, R, rfl⟩ := hx
  have := hashBytes_eq
  rw [Security.messageDigestInput_length']
  omega

/-- An encoding input is 66 bytes. -/
theorem length_of_mem_encodingClass {lay : Layer} {x : HashInput} (hx : x ∈ encodingClass lay) :
    x.length = 66 := by
  obtain ⟨P, tree, leaf, msg, c, hmsg, rfl⟩ := hx
  have := hashBytes_eq
  have hc : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
  rw [Security.tweakableHashInput_length', List.length_append, hc, hmsg]
  omega

theorem not_mem_digestClass_of_mem_tweakClass {x : HashInput} (hx : x ∈ tweakClass) :
    x ∉ digestClass := by
  rintro ⟨P', root, m, R, h⟩
  obtain ⟨P, d, p, k, -, hp, rfl⟩ := hx
  have := congrArg List.length h
  rw [Security.messageDigestInput_length', Security.tweakableHashInput_length', hp] at this
  have := Security.hashBytes_mul_ne k
  omega

theorem not_mem_encodingClass_of_mem_tweakClass (lay : Layer) {x : HashInput}
    (hx : x ∈ tweakClass) : x ∉ encodingClass lay := by
  rintro ⟨P', tree, leaf, msg, c, hmsg, h⟩
  obtain ⟨P, d, p, k, hd, hp, rfl⟩ := hx
  obtain ⟨hf, -, -⟩ := Security.tweakableInput_injective h
  cases d <;>
    first
    | exact hd _ _ _ rfl
    | (have ht := congrArg TweakFields.type hf
       simp [hashDomainFields, treeFields, instanceFields] at ht)

theorem tweakClass_disjoint_searchClass : Disjoint tweakClass searchClass := by
  rw [Set.disjoint_left]
  rintro x hx (hd | he)
  · exact not_mem_digestClass_of_mem_tweakClass hx hd
  · obtain ⟨lay, he⟩ := Set.mem_iUnion.1 he
    exact not_mem_encodingClass_of_mem_tweakClass lay hx he

theorem randomizerClass_disjoint_searchClass : Disjoint randomizerClass searchClass := by
  rw [Set.disjoint_left]
  rintro x hx (hd | he)
  · have := length_of_mem_randomizerClass hx
    have := length_of_mem_digestClass hd
    omega
  · obtain ⟨lay, he⟩ := Set.mem_iUnion.1 he
    have := length_of_mem_randomizerClass hx
    have := length_of_mem_encodingClass he
    omega

theorem digestClass_subset_searchClass : digestClass ⊆ searchClass :=
  Set.subset_union_left

theorem encodingClass_subset_searchClass (lay : Layer) : encodingClass lay ⊆ searchClass :=
  fun _ hx ↦ Or.inr (Set.mem_iUnion.2 ⟨lay, hx⟩)

theorem not_mem_stageClass_of_mem_encodingClass {lay : Layer} {i : ℕ} (hi : i ≤ lay.val)
    {x : HashInput} (hx : x ∈ encodingClass lay) : x ∉ stageClass i := by
  rintro (((ht | hr) | hd) | he)
  · exact not_mem_encodingClass_of_mem_tweakClass lay ht hx
  · have := length_of_mem_randomizerClass hr
    have := length_of_mem_encodingClass hx
    omega
  · have := length_of_mem_digestClass hd
    have := length_of_mem_encodingClass hx
    omega
  · obtain ⟨lay', hlt, he⟩ := Set.mem_iUnion₂.1 he
    obtain ⟨P, tree, leaf, msg, c, -, rfl⟩ := hx
    obtain ⟨P', tree', leaf', msg', c', -, h⟩ := he
    obtain ⟨hf, -, -⟩ := Security.tweakableInput_injective h
    have hlay : lay = lay' := (Security.treeFields_inj hf).1
    subst hlay
    omega

theorem baseClass_subset_stageClass (i : ℕ) : baseClass ⊆ stageClass i :=
  fun _ hx ↦ Or.inl (Or.inl hx)

theorem stageClass_mono {i j : ℕ} (h : i ≤ j) : stageClass i ⊆ stageClass j :=
  Set.union_subset_union_right _ (Set.iUnion₂_subset fun lay hlay ↦
    Set.subset_iUnion₂_of_subset lay (lt_of_lt_of_le hlay h) subset_rfl)

theorem encodingClass_subset_stageClass (lay : Layer) : encodingClass lay ⊆ stageClass (lay.val + 1) :=
  fun _ hx ↦ Or.inr (Set.mem_iUnion₂.2 ⟨lay, Nat.lt_succ_self _, hx⟩)

end leanSphincs.Signing
