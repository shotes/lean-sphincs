module

public import Proof.Quantum.StaticWave.GraphCalls

@[expose] public section

/-! The structural labels the graph signer reads once a digest has landed on an index. The trial words
read one label per layer, the message of the key: a tree root, or `T_k` at the bottom layer. The assembled
signature reads the tree authentication paths, the FORS paths above the leaves, the sibling of every selected
FORS leaf and, per chain, the label one step below the revealed digit when that digit is positive. Every other
coordinate the signature discloses is a secret: the secret of a selected FORS leaf, or the start of a chain
whose digit is `0`. -/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Wots Stopped Concrete Completeness Security Security.GraphView
  Security.Graph Security.PrunedGraph Security.GraphCorrectness leanSphincs.Quantum

variable [Params]

section positions

/-- The position whose label is the message of the key of `index` at `lay`: the root of the tree below it,
or `T_k` of the FORS instance at the bottom layer. -/
def keyPosition (index : Index) (lay : Layer) : Position :=
  if hbelow : lay.val + 1 < numLayers then
    treePosition ⟨lay.val + 1, hbelow⟩ (childTree lay (treeIndexAt index lay) (leafIndexAt index lay))
      (layerHeight ⟨lay.val + 1, hbelow⟩) (layerHeight_le _) ⟨0, Nat.two_pow_pos _⟩
  else .froots (childTree lay (treeIndexAt index lay) (leafIndexAt index lay))

/-- The labels the trial words of `index` read: one per layer. -/
def wordNeeds (index : Index) : Finset Position := Finset.univ.image (keyPosition index)

/-- The sibling node at `level` on the authentication path of `leaf` in `tree`. -/
def pathPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (level : Fin (layerHeight lay)) :
    Position :=
  treePosition lay tree level.val (Nat.le_of_lt (level.isLt.trans_le (layerHeight_le lay)))
    ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
      Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩

/-- The sibling node at `level` on the FORS path of `leaf`: the sibling leaf at level `0`. -/
def forsPathPosition (index : Index) (κ : FTree) (leaf : FLeaf) (level : FLevel) : Position :=
  forsPosition index κ level.val (Nat.le_of_lt level.isLt)
    ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
      Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt)
        (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩

/-- The chain step whose label is the value at a positive `digit`. -/
def chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    Position :=
  .chain lay tree leaf chain ⟨digit.val - 1, by have := digit.isLt; have := two_le_chainLength; omega⟩

/-- The labels the FORS openings of the selected `leaves` read. -/
def forsNeeds (index : Index) (leaves : FTree → FLeaf) : Finset Position :=
  Finset.univ.image fun x : FTree × FLevel => forsPathPosition index x.1 (leaves x.1) x.2

/-- The labels the signature of layer `lay` reads: its path, and the chains of positive digits. -/
def layerNeeds (index : Index) (found : Layer → Counter × Encoding) (lay : Layer) : Finset Position :=
  Finset.univ.image (pathPosition lay (treeIndexAt index lay) (leafIndexAt index lay)) ∪
    (Finset.univ.filter fun chain => 0 < ((found lay).2 chain).val).image fun chain =>
      chainPosition lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain)

/-- The labels the assembled signature at `index` reads, given its leaves and words. -/
def sigNeeds (index : Index) (leaves : FTree → FLeaf) (found : Layer → Counter × Encoding) :
    Finset Position :=
  forsNeeds index leaves ∪ Finset.univ.biUnion (layerNeeds index found)

theorem card_wordNeeds_le (index : Index) : (wordNeeds index).card ≤ numLayers :=
  Finset.card_image_le.trans_eq (by simp)

theorem card_forsNeeds_le (index : Index) (leaves : FTree → FLeaf) :
    (forsNeeds index leaves).card ≤ forsTrees * forsHeight :=
  Finset.card_image_le.trans_eq (by simp)

theorem card_layerNeeds_le (index : Index) (found : Layer → Counter × Encoding) (lay : Layer) :
    (layerNeeds index found lay).card ≤ maxLayerHeight + numChains := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans ((Finset.card_fin _).trans_le (layerHeight_le lay))
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))

theorem card_sigNeeds_le (index : Index) (leaves : FTree → FLeaf) (found : Layer → Counter × Encoding) :
    (sigNeeds index leaves found).card ≤
      forsTrees * forsHeight + numLayers * (maxLayerHeight + numChains) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_forsNeeds_le index leaves) ?_)
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun lay _ ↦
    card_layerNeeds_le index found lay).trans_eq ?_)
  simp

end positions

section shapes

theorem treePosition_cases (lay : Layer) (tree : TreeIndex) (level : ℕ) (h : level ≤ maxLayerHeight)
    (x : LeafIndex) :
    (∃ lay' tree' leaf, treePosition lay tree level h x = .leaf lay' tree' leaf) ∨
      ∃ lay' tree' level' node, treePosition lay tree level h x = .node lay' tree' level' node := by
  cases level with
  | zero => exact Or.inl ⟨_, _, _, rfl⟩
  | succ level => exact Or.inr ⟨_, _, _, _, rfl⟩

theorem treePosition_ne_chain (lay : Layer) (tree : TreeIndex) (level : ℕ) (h : level ≤ maxLayerHeight)
    (x : LeafIndex) (lay' : Layer) (tree' : TreeIndex) (leaf' : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) : treePosition lay tree level h x ≠ .chain lay' tree' leaf' chain step := by
  cases level <;> simp [treePosition]

theorem treePosition_ne_fleaf (lay : Layer) (tree : TreeIndex) (level : ℕ) (h : level ≤ maxLayerHeight)
    (x : LeafIndex) (index : Index) (κ : FTree) (leaf : FLeaf) :
    treePosition lay tree level h x ≠ .fleaf index κ leaf := by
  cases level <;> simp [treePosition]

theorem treePosition_ne_fnode (lay : Layer) (tree : TreeIndex) (level : ℕ) (h : level ≤ maxLayerHeight)
    (x : LeafIndex) (index : Index) (κ : FTree) (flevel : FLevel)
    (nd : Fin (2 ^ (forsHeight - (flevel.val + 1)))) :
    treePosition lay tree level h x ≠ .fnode index κ flevel nd := by
  cases level <;> simp [treePosition]

theorem forsPosition_ne_chain (index : Index) (κ : FTree) (level : ℕ) (h : level ≤ forsHeight) (x : FLeaf)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) (step : ChainStep) :
    forsPosition index κ level h x ≠ .chain lay tree leaf chain step := by
  cases level <;> simp [forsPosition]

theorem forsPathPosition_eq_fleaf_iff (index : Index) (κ : FTree) (leaf : FLeaf) (level : FLevel)
    (index' : Index) (κ' : FTree) (leaf' : FLeaf) :
    forsPathPosition index κ leaf level = .fleaf index' κ' leaf' ↔
      level.val = 0 ∧ index' = index ∧ κ' = κ ∧ leaf' = sib leaf := by
  obtain ⟨_ | level, hlevel⟩ := level
  · simp only [forsPathPosition, forsPosition, Position.fleaf.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, Fin.ext (by simp [sib])⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, Fin.ext (by simp [sib])⟩
  · simp [forsPathPosition, forsPosition]

theorem fleaf_mem_forsNeeds (index : Index) (leaves : FTree → FLeaf) (κ : FTree) :
    Position.fleaf index κ (sib (leaves κ)) ∈ forsNeeds index leaves :=
  Finset.mem_image.mpr ⟨(κ, ⟨0, by have := Params.forsHeight_ge; omega⟩), Finset.mem_univ _,
    (forsPathPosition_eq_fleaf_iff _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem forsPathPosition_mem_forsNeeds (index : Index) (leaves : FTree → FLeaf) (κ : FTree)
    (level : FLevel) : forsPathPosition index κ (leaves κ) level ∈ forsNeeds index leaves :=
  Finset.mem_image.mpr ⟨(κ, level), Finset.mem_univ _, rfl⟩

theorem mem_wordNeeds {index : Index} {p : Position} :
    p ∈ wordNeeds index ↔ ∃ lay, keyPosition index lay = p := by
  simp [wordNeeds]

theorem keyPosition_mem_wordNeeds (index : Index) (lay : Layer) :
    keyPosition index lay ∈ wordNeeds index :=
  mem_wordNeeds.mpr ⟨lay, rfl⟩

/-- The trial words read only tree roots and FORS keys. -/
theorem keyPosition_cases (index : Index) (lay : Layer) :
    (∃ lay' tree leaf, keyPosition index lay = .leaf lay' tree leaf) ∨
      (∃ lay' tree level node, keyPosition index lay = .node lay' tree level node) ∨
      ∃ index', keyPosition index lay = .froots index' := by
  unfold keyPosition
  split
  · exact (treePosition_cases _ _ _ _ _).imp_right Or.inl
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem chain_not_mem_wordNeeds (index : Index) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (step : ChainStep) : Position.chain lay tree leaf chain step ∉ wordNeeds index := by
  rw [mem_wordNeeds]
  rintro ⟨lay', h⟩
  rcases keyPosition_cases index lay' with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;>
    rw [h'] at h <;> cases h

theorem fleaf_not_mem_wordNeeds (index index' : Index) (κ : FTree) (leaf : FLeaf) :
    Position.fleaf index' κ leaf ∉ wordNeeds index := by
  rw [mem_wordNeeds]
  rintro ⟨lay', h⟩
  rcases keyPosition_cases index lay' with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;>
    rw [h'] at h <;> cases h

theorem fnode_not_mem_wordNeeds (index index' : Index) (κ : FTree) (level : FLevel)
    (nd : Fin (2 ^ (forsHeight - (level.val + 1)))) : Position.fnode index' κ level nd ∉ wordNeeds index := by
  rw [mem_wordNeeds]
  rintro ⟨lay', h⟩
  rcases keyPosition_cases index lay' with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;>
    rw [h'] at h <;> cases h

theorem pathPosition_mem_sigNeeds (index : Index) (leaves : FTree → FLeaf)
    (found : Layer → Counter × Encoding) (lay : Layer) (level : Fin (layerHeight lay)) :
    pathPosition lay (treeIndexAt index lay) (leafIndexAt index lay) level ∈ sigNeeds index leaves found :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lay, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)

theorem chainPosition_mem_sigNeeds (index : Index) (leaves : FTree → FLeaf)
    (found : Layer → Counter × Encoding) (lay : Layer) (chain : ChainIndex)
    (hpos : 0 < ((found lay).2 chain).val) :
    chainPosition lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain) ∈
      sigNeeds index leaves found :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lay, Finset.mem_univ _,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))⟩)

/-- The only chain labels the signature reads are one step below its positive digits. -/
theorem chain_mem_sigNeeds {index : Index} {leaves : FTree → FLeaf} {found : Layer → Counter × Encoding}
    {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex} {chain : ChainIndex} {step : ChainStep} :
    Position.chain lay tree leaf chain step ∈ sigNeeds index leaves found ↔
      tree = treeIndexAt index lay ∧ leaf = leafIndexAt index lay ∧ 0 < ((found lay).2 chain).val ∧
        step.val + 1 = ((found lay).2 chain).val := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      exact (forsPosition_ne_chain _ _ _ _ _ _ _ _ _ _ hx).elim
    · obtain ⟨lay', -, h⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
        exact (treePosition_ne_chain _ _ _ _ _ _ _ _ _ _ hx).elim
      · obtain ⟨c, hc, hx⟩ := Finset.mem_image.mp h
        simp only [chainPosition, Position.chain.injEq] at hx
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
        have hpos := (Finset.mem_filter.mp hc).2
        exact ⟨rfl, rfl, hpos, by simp only; omega⟩
  · rintro ⟨rfl, rfl, hpos, hstep⟩
    have h := chainPosition_mem_sigNeeds index leaves found lay chain hpos
    rwa [chainPosition, show (⟨((found lay).2 chain).val - 1, _⟩ : ChainStep) = step from
      Fin.ext (by simp only; omega)] at h

/-- The only FORS leaf labels the signature reads are the siblings of the selected leaves. -/
theorem fleaf_mem_sigNeeds {index : Index} {leaves : FTree → FLeaf} {found : Layer → Counter × Encoding}
    {index' : Index} {κ : FTree} {leaf : FLeaf} :
    Position.fleaf index' κ leaf ∈ sigNeeds index leaves found ↔ index' = index ∧ leaf = sib (leaves κ) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      obtain ⟨-, rfl, rfl, rfl⟩ := (forsPathPosition_eq_fleaf_iff _ _ _ _ _ _ _).mp hx
      exact ⟨rfl, rfl⟩
    · obtain ⟨lay', -, h⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
        exact (treePosition_ne_fleaf _ _ _ _ _ _ _ _ hx).elim
      · obtain ⟨c, -, hx⟩ := Finset.mem_image.mp h
        cases hx
  · rintro ⟨rfl, rfl⟩
    exact Finset.mem_union_left _ (fleaf_mem_forsNeeds _ leaves κ)

theorem froots_not_mem_sigNeeds (index index' : Index) (leaves : FTree → FLeaf)
    (found : Layer → Counter × Encoding) : Position.froots index' ∉ sigNeeds index leaves found := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨⟨κ, ⟨_ | level, _⟩⟩, -, hx⟩ := Finset.mem_image.mp h <;>
      simp [forsPathPosition, forsPosition] at hx
  · obtain ⟨lay', -, h⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨_ | level, _⟩, -, hx⟩ := Finset.mem_image.mp h <;>
        simp [pathPosition, treePosition] at hx
    · obtain ⟨c, -, hx⟩ := Finset.mem_image.mp h
      cases hx

end shapes

section congr

variable {Y Y' : CanonicalGraphLabels}

theorem keyMessage_congr (index : Index) (lay : Layer)
    (h : Y (keyPosition index lay) = Y' (keyPosition index lay)) :
    (publicData Y).keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay) =
      (publicData Y').keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay) := by
  unfold keyPosition at h
  unfold PublicData.keyMessage
  by_cases hb : lay.val + 1 < numLayers
  · rw [dite_eq_left hb] at h
    simp only [dite_eq_left hb, publicData, h]
  · rw [dite_eq_right hb] at h
    simp only [dite_eq_right hb, publicData, keyLabels, h]

variable (P : PublicParameter)

theorem trialInput_congr {data data' : PublicData} (index : Index) (lay : Layer) (c : ℕ)
    (h : data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay) =
      data'.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) :
    trialInput P data index lay c = trialInput P data' index lay c :=
  Subtype.ext (by simp only [trialInput, h])

theorem tryWord_congr_data {data data' : PublicData} (index : Index) (lay : Layer)
    (h : data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay) =
      data'.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) :
    ∀ n c, tryWord P data index lay n c = tryWord P data' index lay n c
  | 0, _ => rfl
  | n+1, c => by
    simp only [tryWord, trialInput_congr P index lay c h, tryWord_congr_data index lay h n]

/-- The trial words at `index` read only the labels of `wordNeeds index`. -/
theorem tryWord_congr (index : Index) (hY : ∀ p ∈ wordNeeds index, Y p = Y' p) (lay : Layer) (n c : ℕ) :
    tryWord P (publicData Y) index lay n c = tryWord P (publicData Y') index lay n c :=
  tryWord_congr_data P index lay
    (keyMessage_congr index lay (hY _ (keyPosition_mem_wordNeeds index lay))) n c

theorem sequence_tryWord_congr (index : Index) (hY : ∀ p ∈ wordNeeds index, Y p = Y' p) (n c : ℕ) :
    sequenceFin (fun lay ↦ tryWord P (publicData Y) index lay n c) =
      sequenceFin (fun lay ↦ tryWord P (publicData Y') index lay n c) := by
  simp only [tryWord_congr P index hY]

variable {ots ots' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest} {fts fts' : ForsSecrets}
  {index : Index} {leaves : FTree → FLeaf} {found : Layer → Counter × Encoding}

/-- The chain values read the labels one step below the positive digits and the chain starts at digit
`0`. -/
theorem assembledValues_congr (hY : ∀ p ∈ sigNeeds index leaves found, Y p = Y' p)
    (hots : ∀ lay chain, ((found lay).2 chain).val = 0 →
      ots lay (treeIndexAt index lay) (leafIndexAt index lay) chain =
        ots' lay (treeIndexAt index lay) (leafIndexAt index lay) chain) :
    assembledValues (HiddenGraph.coordinates ots fts Y) index found =
      assembledValues (HiddenGraph.coordinates ots' fts' Y') index found := by
  funext lay chain
  simp only [assembledValues, HiddenGraph.coordinates]
  by_cases hz : ((found lay).2 chain).val = 0
  · simp only [dite_eq_left hz, hots lay chain hz]
  · simp only [dite_eq_right hz]
    exact congrArg truncateHash
      (hY _ (chainPosition_mem_sigNeeds index leaves found lay chain (Nat.pos_of_ne_zero hz)))

/-- The layer signatures read the authentication paths. -/
theorem layerSignatures_congr (hY : ∀ p ∈ sigNeeds index leaves found, Y p = Y' p)
    (values : Layer → ChainIndex → Digest) :
    layerSignatures (publicData Y) index found values = layerSignatures (publicData Y') index found values := by
  funext lay
  simp only [layerSignatures, LayerSignature.mk.injEq, true_and]
  funext level
  exact congrArg truncateHash (hY _ (pathPosition_mem_sigNeeds index leaves found lay level))

/-- The FORS openings read the FORS paths, the siblings of the selected leaves and their secrets. -/
theorem assembledFors_congr (hY : ∀ p ∈ sigNeeds index leaves found, Y p = Y' p)
    (hfts : ∀ κ, fts index κ (leaves κ) = fts' index κ (leaves κ)) :
    assembledFors (publicData Y) (HiddenGraph.coordinates ots fts Y) index leaves =
      assembledFors (publicData Y') (HiddenGraph.coordinates ots' fts' Y') index leaves := by
  have hfors (p) (hp : p ∈ forsNeeds index leaves) : Y p = Y' p := hY p (Finset.mem_union_left _ hp)
  funext κ
  simp only [assembledFors, HiddenGraph.coordinates, TreeOpening.mk.injEq]
  refine ⟨by simpa using hfts κ, ?_⟩
  funext level
  unfold treePathOf
  by_cases hl : level.val = 0
  · simp only [ite_eq_left hl]
    exact congrArg truncateHash (hfors _ (fleaf_mem_forsNeeds index leaves κ))
  · simp only [ite_eq_right hl, publicData]
    exact congrArg truncateHash (hfors _ (forsPathPosition_mem_forsNeeds index leaves κ level))

/-- The assembled signature at a landed index reads only `sigNeeds`, the secrets of the selected FORS leaves
and the chain starts at digit `0`. -/
theorem opening_congr (hY : ∀ p ∈ sigNeeds index leaves found, Y p = Y' p)
    (hfts : ∀ κ, fts index κ (leaves κ) = fts' index κ (leaves κ))
    (hots : ∀ lay chain, ((found lay).2 chain).val = 0 →
      ots lay (treeIndexAt index lay) (leafIndexAt index lay) chain =
        ots' lay (treeIndexAt index lay) (leafIndexAt index lay) chain) (r : Randomness) :
    (⟨r, assembledFors (publicData Y) (HiddenGraph.coordinates ots fts Y) index leaves,
      layerSignatures (publicData Y) index found
        (assembledValues (HiddenGraph.coordinates ots fts Y) index found)⟩ : Signature) =
    ⟨r, assembledFors (publicData Y') (HiddenGraph.coordinates ots' fts' Y') index leaves,
      layerSignatures (publicData Y') index found
        (assembledValues (HiddenGraph.coordinates ots' fts' Y') index found)⟩ := by
  rw [assembledFors_congr hY hfts, assembledValues_congr hY hots, layerSignatures_congr hY]

end congr

end leanSphincs.QuantumGame.StaticWave.GraphSigner
