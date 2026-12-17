module

public import Proof.Qrom.Assembly.JudgeChain

@[expose] public section

/-! # Top-down reading of hypertree folds and FORS keys against the reference labels

* `tPos`, `fPos`: the positions of a layer's tree and of a FORS tree, by level and index
  (`GraphCorrectness.treePosition`, `GraphCorrectness.forsPosition`).
* `tPos_children_AB`: the children of a retained tree node are retained or a boundary (the kept
  part, the spine and its off-spine siblings in the top tree; whole trees below).
* `tree_td`: a layer fold reaching the label of its root is a hit of `BadH`, or starts at the label
  of its leaf position, which has a reference entry, every read answering as `fG`.
* `fors_td`: a recovered FORS key equal to the label of `T_k` is a hit, or every read answers as `fG`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment

variable [Params] [ShakeTable]

/-- The position of a layer's tree at a level and index (the leaves at level `0`). -/
noncomputable def tPos (lay : Layer) (tree : TreeIndex) (l j : ℕ) : Position :=
  if h : l ≤ maxLayerHeight ∧ j < 2 ^ maxLayerHeight then treePosition lay tree l h.1 ⟨j, h.2⟩
  else .leaf lay tree 0

theorem tPos_succ (lay : Layer) (tree : TreeIndex) {l j : ℕ} (hl : l + 1 ≤ maxLayerHeight)
    (hj : j < 2 ^ maxLayerHeight) : tPos lay tree (l + 1) j = .node lay tree ⟨l, by omega⟩ ⟨j, hj⟩ := by
  rw [tPos, dite_eq_left ⟨hl, hj⟩]; rfl

theorem tPos_zero (lay : Layer) (tree : TreeIndex) {j : ℕ} (hj : j < 2 ^ maxLayerHeight) :
    tPos lay tree 0 j = .leaf lay tree ⟨j, hj⟩ := by
  rw [tPos, dite_eq_left ⟨Nat.zero_le _, hj⟩]; rfl

variable (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
  (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

theorem slots_tPos (lay : Layer) (tree : TreeIndex) {l j : ℕ} (hl : l + 1 ≤ maxLayerHeight)
    (hj2 : 2 * j + 1 < 2 ^ maxLayerHeight) :
    canonicalGraphSlots ots fts (labels sur v) (tPos lay tree (l + 1) j) =
      [lbl sur v (tPos lay tree l (2 * j)), lbl sur v (tPos lay tree l (2 * j + 1))] := by
  rw [tPos_succ lay tree hl (by omega)]
  cases l with
  | zero =>
    rw [tPos_zero lay tree (by omega), tPos_zero lay tree hj2]
    simp [canonicalGraphSlots, Position.children, hj2, lbl]
  | succ l =>
    rw [tPos_succ lay tree (by omega) (by omega), tPos_succ lay tree (by omega) hj2]
    simp [canonicalGraphSlots, Position.children, hj2, lbl]

theorem boundary_tPos_one (l : ℕ) (hlower : keptHeight topLayer ≤ l) (hl : l < maxLayerHeight) :
    ∃ d, boundary sur (tPos topLayer rootTree l 1) = some d := by
  have h1 : 1 < 2 ^ maxLayerHeight := Nat.one_lt_two_pow (by omega)
  have hb : boundaryIndex l = 1 := by simp [boundaryIndex, spineIndex]
  cases l with
  | zero =>
    have hk : keptHeight topLayer = 0 := by omega
    rw [tPos_zero topLayer rootTree h1]
    refine ⟨sur ⟨0, maxLayerHeight_pos⟩, ?_⟩
    simp [boundary, hk, hb]
  | succ l =>
    rw [tPos_succ topLayer rootTree (by omega) h1]
    refine ⟨sur ⟨l + 1, hl⟩, ?_⟩
    simp [boundary, hl, hlower, hb]

theorem tPos_children_AB (lay : Layer) (tree : TreeIndex) {l j : ℕ}
    (hl : l + 1 ≤ layerHeight lay) (hj : j < 2 ^ (layerHeight lay - (l + 1)))
    (ha : active (tPos lay tree (l + 1) j)) :
    AB sur (tPos lay tree l (2 * j)) ∧ AB sur (tPos lay tree l (2 * j + 1)) := by
  have hmax := layerHeight_le lay
  have hc := child_index_bound hl hj
  have hcm : 2 * j + 1 < 2 ^ maxLayerHeight :=
    hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos : ∀ c (hcm : c < 2 ^ maxLayerHeight),
      tPos lay tree l c = treePosition lay tree l (by omega) ⟨c, hcm⟩ := fun c hcm ↦ by
    rw [tPos, dite_eq_left ⟨by omega, hcm⟩]
  rw [tPos_succ lay tree (by omega) (by omega)] at ha
  change NodeActive lay tree (l + 1) j at ha
  have hKL := Completeness.keptHeight_le lay
  unfold NodeActive at ha
  by_cases htop : lay = topLayer
  · subst htop
    rw [ite_eq_left rfl] at ha
    obtain ⟨rfl, hk⟩ := ha
    unfold KeptNode at hk
    by_cases hle : l + 1 ≤ keptHeight topLayer
    · rw [ite_eq_left hle] at hk
      have hsub : keptHeight topLayer - l = keptHeight topLayer - (l + 1) + 1 := by omega
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · rw [hpos _ (by omega)]
        refine treePosition_active_below topLayer rootTree treeActive_rootTree l _ (by omega) _
          (by change 2 * j < _; omega) ?_
        change 2 * j / _ = 0
        rw [hsub, show 2 * j = 2 * j + 0 by omega, double_div_pow _ _ 0 (by decide)]
        exact hk
      · rw [hpos _ hcm]
        refine treePosition_active_below topLayer rootTree treeActive_rootTree l _ (by omega) _ hc ?_
        change (2 * j + 1) / _ = 0
        rw [hsub, double_div_pow _ _ 1 (by decide)]
        exact hk
    · rw [ite_eq_right hle] at hk
      have hj0 : j = 0 := by simpa [spineIndex] using hk
      subst hj0
      refine ⟨Or.inl ?_, Or.inr ?_⟩
      · have hsa := spinePosition_active l (by omega) (by omega)
        rw [hpos _ (by omega)]
        have he : (⟨2 * 0, by omega⟩ : LeafIndex) = ⟨spineIndex l, (spineIndex_range l (by omega)
            (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩ :=
          Fin.ext (by simp [spineIndex])
        rw [he]
        exact hsa
      · simpa using boundary_tPos_one sur l (by omega) (by omega)
  · rw [ite_eq_right htop] at ha
    obtain ⟨-, leaf0, hka, -⟩ := ha
    have htree := ((keyActive_iff _ _ _).1 hka).1
    have hkh : keptHeight lay = layerHeight lay :=
      Completeness.keptHeight_of_ne_top lay (fun e ↦ htop (Fin.ext e))
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [hpos _ (by omega)]
      exact treePosition_active_below lay tree htree l _ (by omega) _ (by change 2 * j < _; omega)
        (by change 2 * j / _ = 0; rw [hkh]; exact Nat.div_eq_of_lt (by omega))
    · rw [hpos _ hcm]
      exact treePosition_active_below lay tree htree l _ (by omega) _ hc
        (by change (2 * j + 1) / _ = 0; rw [hkh]; exact Nat.div_eq_of_lt hc)

theorem div_lt_of_lt_pow {leaf h l : ℕ} (hleaf : leaf < 2 ^ h) (hl : l ≤ h) :
    leaf / 2 ^ l < 2 ^ (h - l) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← pow_add, Nat.sub_add_cancel hl]
  exact hleaf

variable {ots fts sur v} {M : Type} {hard : Address → Prop} {tr : List HashInput}
  {root : Digest} {S : KeptDisclosures} {ex : Address → Prop} {sel : SelMem}
  {static : Address → Prop} {P : PublicParameter}

/-- **Top-down layer fold.** -/
theorem tree_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hleaf : leaf.val < 2 ^ layerHeight lay)
    (path : ℕ → Digest) (value : Digest)
    (hval : evalWithAnswerFn fA (treeFold P lay tree leaf path (layerHeight lay) value) =
      lbl sur v (tPos lay tree (layerHeight lay) 0))
    (hab : AB sur (tPos lay tree (layerHeight lay) 0))
    (hheld : ∀ x ∈ queriedInputs fA (treeFold P lay tree leaf path (layerHeight lay) value),
      Held tr s fA x) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      (value = lbl sur v (.leaf lay tree leaf) ∧ AB sur (.leaf lay tree leaf) ∧
        ∀ x ∈ queriedInputs fA (treeFold P lay tree leaf path (layerHeight lay) value),
          fA x = fG x) := by
  have hmax := layerHeight_le lay
  have h0 : leaf.val / 2 ^ layerHeight lay = 0 := Nat.div_eq_of_lt hleaf
  have hbnd : ∀ l, l < layerHeight lay → leaf.val / 2 ^ (l + 1) < 2 ^ (layerHeight lay - (l + 1)) :=
    fun l hl ↦ div_lt_of_lt_pow hleaf (by omega)
  have hbm : ∀ l, l < layerHeight lay → 2 * (leaf.val / 2 ^ (l + 1)) + 1 < 2 ^ maxLayerHeight :=
    fun l hl ↦ (child_index_bound (by omega) (hbnd l hl)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← merkleFold_treeFold] at hheld
  rw [← merkleFold_treeFold] at hval
  have hmt := merkle_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG
    G hW (fun level index ↦ .node lay tree level index) leaf.val path value (tPos lay tree)
    (tPos lay tree) (layerHeight lay) (fun _ _ _ ↦ rfl)
    (fun l hl ↦ by rw [tPos_succ lay tree (by omega) (by have := hbm l hl; omega)]; rfl)
    (fun l hl _ ↦ slots_tPos ots fts sur v lay tree (by omega) (hbm l hl))
    (fun l hl ha ↦ tPos_children_AB sur lay tree (by omega) (hbnd l hl) ha)
    (layerHeight lay) le_rfl (by rw [h0]; exact hval) (by rw [h0]; exact hab) hheld
  simp only [tPos_zero lay tree leaf.isLt, Fin.eta] at hmt
  rcases hmt with hbad | ⟨hv, hab0, hag⟩
  · exact Or.inl hbad
  refine Or.inr ⟨hv, hab0, ?_⟩
  rw [← merkleFold_treeFold]
  exact hag

/-- The position of a FORS tree at a level and index (the leaves at level `0`). -/
noncomputable def fPos (index : Index) (κ : FTree) (l j : ℕ) : Position :=
  if h : l ≤ forsHeight ∧ j < 2 ^ forsHeight then forsPosition index κ l h.1 ⟨j, h.2⟩
  else .froots index

theorem fPos_succ (index : Index) (κ : FTree) {l j : ℕ} (hl : l + 1 ≤ forsHeight)
    (hj : j < 2 ^ (forsHeight - (l + 1))) :
    fPos index κ (l + 1) j = .fnode index κ ⟨l, by omega⟩ ⟨j, hj⟩ := by
  have hj' : j < 2 ^ forsHeight := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [fPos, dite_eq_left ⟨hl, hj'⟩]
  simp only [forsPosition]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hj)

theorem fPos_zero (index : Index) (κ : FTree) {j : ℕ} (hj : j < 2 ^ forsHeight) :
    fPos index κ 0 j = .fleaf index κ ⟨j, hj⟩ := by
  rw [fPos, dite_eq_left ⟨Nat.zero_le _, hj⟩]; rfl

theorem active_fPos (index : Index) (κ : FTree) (l j : ℕ) : active (fPos index κ l j) := by
  unfold fPos
  split_ifs
  · cases l <;> trivial
  · trivial

theorem fPos_root (index : Index) (κ : FTree) : fPos index κ forsHeight 0 = Position.froot index κ := by
  have ha := Params.forsHeight_ge
  have key : ∀ n, n = forsHeight - 1 + 1 → fPos index κ n 0 = Position.froot index κ := by
    intro n hn
    subst hn
    apply Position.domain_injective
    rw [fPos_succ index κ (l := forsHeight - 1) (j := 0) (by omega) (Nat.two_pow_pos _)]
    simp [Position.domain, Position.froot, rootLevel]
  exact key forsHeight (by omega)

theorem slots_fPos (index : Index) (κ : FTree) {l j : ℕ} (hl : l + 1 ≤ forsHeight)
    (hj : j < 2 ^ (forsHeight - (l + 1))) :
    canonicalGraphSlots ots fts (labels sur v) (fPos index κ (l + 1) j) =
      [lbl sur v (fPos index κ l (2 * j)), lbl sur v (fPos index κ l (2 * j + 1))] := by
  have hc := child_index_bound hl hj
  rw [fPos_succ index κ hl hj]
  cases l with
  | zero =>
    rw [Nat.sub_zero] at hc
    rw [fPos_zero index κ (by omega), fPos_zero index κ (by omega)]
    simp [canonicalGraphSlots, Position.children, lbl]
  | succ l =>
    rw [fPos_succ index κ (by omega) (by omega), fPos_succ index κ (by omega) (by omega)]
    simp [canonicalGraphSlots, Position.children, lbl]

/-- **Top-down FORS tree.** -/
theorem forsTree_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (index : Index) (κ : FTree) (leaf : FLeaf) (opening : TreeOpening)
    (hval : evalWithAnswerFn fA (treeRecover P index κ leaf opening) =
      lbl sur v (Position.froot index κ))
    (hheld : ∀ x ∈ queriedInputs fA (treeRecover P index κ leaf opening), Held tr s fA x) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      ∀ x ∈ queriedInputs fA (treeRecover P index κ leaf opening), fA x = fG x := by
  have ha := Params.forsHeight_ge
  let xl := tweakableHashInput P (.forsLeaf index κ leaf) (bytesLE hashBytes opening.secret)
  let value := truncateHash (fA xl)
  have hq : queriedInputs fA (treeRecover P index κ leaf opening) =
      xl :: queriedInputs fA (merkleFold P (Fors.forsDomain index κ) leaf.val
        (Fors.extendPath opening.path) forsHeight value) := by
    rw [Fors.merkleFold_forsFold _ _ _ _ _ _ le_rfl, treeRecover, queriedInputs_bind, forsLeafHash,
      queriedInputs_tweakableHash, Completeness.eval_tweakableHash]
    rfl
  have hev : evalWithAnswerFn fA (treeRecover P index κ leaf opening) =
      merkleValue fA P (Fors.forsDomain index κ) leaf.val (Fors.extendPath opening.path) value
        forsHeight := by
    rw [merkleValue, Fors.merkleFold_forsFold _ _ _ _ _ _ le_rfl, treeRecover, evalWithAnswerFn_bind,
      forsLeafHash, Completeness.eval_tweakableHash]
  rw [hq] at hheld ⊢
  have hbnd : ∀ l, l < forsHeight → leaf.val / 2 ^ (l + 1) < 2 ^ (forsHeight - (l + 1)) :=
    fun l hl ↦ div_lt_of_lt_pow leaf.isLt (by omega)
  have h0 : leaf.val / 2 ^ forsHeight = 0 := Nat.div_eq_of_lt leaf.isLt
  have hmt := merkle_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG
    G hW (Fors.forsDomain index κ) leaf.val (Fors.extendPath opening.path) value (fPos index κ)
    (fPos index κ) forsHeight (fun _ _ _ ↦ rfl)
    (fun l hl ↦ by
      rw [fPos_succ index κ (by omega) (hbnd l hl), Fors.forsDomain,
        dite_eq_left ⟨Nat.succ_pos l, by omega⟩]
      simp only [Position.domain]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hbnd l hl)
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))).symm)
    (fun l hl _ ↦ slots_fPos (ots := ots) (fts := fts) (sur := sur) (v := v) index κ (by omega)
      (hbnd l hl))
    (fun l _ _ ↦ ⟨Or.inl (active_fPos index κ _ _), Or.inl (active_fPos index κ _ _)⟩)
    forsHeight le_rfl (by rw [h0, fPos_root, ← hev]; exact hval) (Or.inl (active_fPos index κ _ _))
    (fun x hx ↦ hheld x (List.mem_cons_of_mem _ hx))
  rcases hmt with hbad | ⟨hv, -, hag⟩
  · exact Or.inl hbad
  simp only [fPos_zero index κ leaf.isLt, Fin.eta] at hv
  obtain ⟨hm, hl, h128, y, hy, hfy⟩ := hheld xl List.mem_cons_self
  have hval' : truncateHash (out y) = truncateHash (labels sur v (.fleaf index κ leaf)) := by
    rw [← hfy]; exact hv
  rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
      (static := static) s (.fleaf index κ leaf) _ (by erw [bytesLE_length]; omega) hl hy hval'
      (Or.inl trivial) with hbad | ⟨ht, hcan, hhw⟩
  · exact Or.inl hbad
  refine Or.inr fun x hx ↦ ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact agree_of_canonical hW ⟨hm, hl, h128, y, hy, hfy⟩ (t := ⟨_, ht⟩) hcan hhw
  · exact hag x hx

/-- **Top-down FORS key.** -/
theorem fors_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hval : evalWithAnswerFn fA (forsRecover P index leaves opening) = lbl sur v (.froots index))
    (hheld : ∀ x ∈ queriedInputs fA (forsRecover P index leaves opening), Held tr s fA x) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      ∀ x ∈ queriedInputs fA (forsRecover P index leaves opening), fA x = fG x := by
  by_cases hb : s ∈ BadH P ots fts sur v root S ex sel hard static
  · exact Or.inl hb
  right
  let roots := fun κ ↦ evalWithAnswerFn fA (treeRecover P index κ (leaves κ) (opening κ))
  let xr := tweakableHashInput P (.forsRoots index) (rootsPayload roots)
  have hq : ∀ x ∈ queriedInputs fA (forsRecover P index leaves opening),
      (∃ κ, x ∈ queriedInputs fA (treeRecover P index κ (leaves κ) (opening κ))) ∨ x = xr := by
    intro x hx
    rw [forsRecover, queriedInputs_bind, List.mem_append, Completeness.eval_sequenceFin,
      forsRootsHash, queriedInputs_tweakableHash, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact Or.inl (mem_seqFin fA _ hx)
    · exact Or.inr hx
  have hxr : xr ∈ queriedInputs fA (forsRecover P index leaves opening) := by
    rw [forsRecover, queriedInputs_bind, List.mem_append, Completeness.eval_sequenceFin,
      forsRootsHash, queriedInputs_tweakableHash, List.mem_singleton]
    exact Or.inr rfl
  obtain ⟨hm, hl, h128, y, hy, hfy⟩ := hheld xr hxr
  have hev : evalWithAnswerFn fA (forsRecover P index leaves opening) = truncateHash (fA xr) := by
    simp only [forsRecover, forsRootsHash, evalWithAnswerFn_bind, Completeness.eval_sequenceFin,
      Completeness.eval_tweakableHash]
    rfl
  have hval' : truncateHash (out y) = truncateHash (labels sur v (.froots index)) := by
    rw [← hfy, ← hev]; exact hval
  have hplen : (rootsPayload roots).length ≠ 2 * hashBytes + 38 := by
    rw [rootsPayload, flatMap_digests_length, List.length_ofFn, hashBytes_eq]
    omega
  rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
      (static := static) s (.froots index) _ hplen hl hy hval' (Or.inl trivial) with
    hbad | ⟨ht, hcan, hhw⟩
  · exact absurd hbad hb
  have hpl := payload_eq_of_input ht hcan
  have hslots : (canonicalGraphSlots ots fts (labels sur v) (.froots index)).flatMap
      (bytesLE hashBytes) = rootsPayload fun κ ↦ lbl sur v (Position.froot index κ) := by
    simp only [canonicalGraphSlots, Position.children, List.map_ofFn, rootsPayload]
    rfl
  rw [hslots] at hpl
  have hroots := rootsPayload_injective hpl
  intro x hx
  rcases hq x hx with ⟨κ, hκ⟩ | rfl
  · refine ((forsTree_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG
      G hW index κ (leaves κ) (opening κ) (congrFun hroots κ) fun x' hx' ↦ hheld x' ?_).resolve_left
      hb) x hκ
    rw [forsRecover, queriedInputs_bind, List.mem_append]
    exact Or.inl (queriedInputs_sequenceFin_component fA _ κ hx')
  · exact agree_of_canonical hW ⟨hm, hl, h128, y, hy, hfy⟩ (t := ⟨_, ht⟩) hcan hhw

end leanSphincs.QuantumGame.Qrom.Assembly

end
