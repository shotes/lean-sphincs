module

public import Proof.Qrom.Assembly.EventTargets
public import Proof.Qrom.Assembly.EventTrace
public import Proof.Classification.Reference
public import Proof.Classification.Accepted
public import Proof.Scheme.Code

@[expose] public section

/-! # The WOTS+C encoding (selection) target

C1's encoding match at a landed key `K` is a queried encoding input `x` of `K`, other than the
selected (first successful) trial of the signer, whose output decodes to the selected word, so its
160-bit truncation is the selected digest (`ReferenceChoice.target`). For a key the signer never
selected the selected word is the fixed codeword `dummyWord`. On the compressed database:

* **The memory** `SelMem`: per key the selected trial's cell and digest (`none` before selection).
* **Enc** (`encTgt`): an encoding cell of `K` (`EncCell`) has the target `d` of its key's selection
  `(c, d)` unless it is the selected cell `c`, and the fixed target `pack dummyWord` while `K` is
  unselected (`encDigest`). Each cell belongs to one key (`encCell_unique`), so one digest:
  `2^-160` (`card_encTgt_le`). Encoding cells carry no structural target (`structTgt_encCell`),
  and honest structural cells no Enc or coverage target (`tgtE_cell`).
* **The full event** `BadE` (struct ∪ Enc ∪ Cov) with the graded-bound hypotheses and the event bound
  of runtime 2 at the same `ε = 2^-160 + coverFraction S` (`eventWeight_runtimeR_badE_le`).
* **The win** (`encTgt_of_match`): an encoding match under a memory recording the honest
  selection puts the queried cell in its Enc target.

The per-read costs of the signer's trial reads (the selection class, at the selection rate) are not
bounded here.
-/

open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment
  TargetSum

variable [Params]

/-! ### Encoding cells and selections -/

/-- The selection memory: per one-time key, the selected trial's cell and digest. -/
abbrev SelMem := OtsKey → Option (Address × Digest)

noncomputable instance : DecidableEq SelMem := Classical.decEq _

noncomputable instance : Fintype SelMem :=
  inferInstanceAs (Fintype (OtsKey → Option (Address × Digest)))

/-- The encoding cells of the key `K` under the public parameter `P`. -/
def EncCell (P : PublicParameter) (K : OtsKey) (z : Address) : Prop :=
  ∃ (msg : HashInput) (c : Counter), msg.length = hashBytes ∧
    z = address (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) (msg ++ bytesBE 4 c))

theorem length_encInput (P : PublicParameter) (K : OtsKey) {msg : HashInput} (c : Counter)
    (hm : msg.length = hashBytes) :
    (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) (msg ++ bytesBE 4 c)).length = 66 := by
  have hb : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
  have := hashBytes_eq
  rw [Short.tweakableHashInput_length, List.length_append, hb, hm]
  omega

/-- **Each cell is an encoding cell of at most one key.** -/
theorem encCell_unique {P : PublicParameter} {K K' : OtsKey} {z : Address} (h : EncCell P K z)
    (h' : EncCell P K' z) : K = K' := by
  obtain ⟨m, c, hm, rfl⟩ := h
  obtain ⟨m', c', hm', he⟩ := h'
  have e := address_inj ((length_encInput P K c hm).le.trans (by norm_num))
    ((length_encInput P K' c' hm').le.trans (by norm_num)) he
  have hf := (tweakableInput_injective e).1
  have hd := hashFields_injective (by trivial) (by trivial) hf
  obtain ⟨h1, h2, h3⟩ := HashDomain.encoding.inj hd
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The Enc digest target of a cell of the key `K`. -/
noncomputable def encDigest (sel : SelMem) (K : OtsKey) (z : Address) : Option Digest :=
  match sel K with
  | some (c, d) => if z = c then none else some d
  | none => some (pack ReferenceChoice.dummyWord)

/-- The values hitting the Enc target of a cell. -/
def encTgt (P : PublicParameter) (sel : SelMem) (z : Address) : Set DigestResponse :=
  {y | ∃ K, EncCell P K z ∧ encDigest sel K z = some (truncateHash (out y))}

open Classical in
noncomputable instance (P : PublicParameter) (sel : SelMem) (z : Address) :
    DecidablePred (· ∈ encTgt P sel z) := fun _ ↦ Classical.propDecidable _

/-- **The Enc target has one digest**: at most `2^96` values. -/
theorem card_encTgt_le (P : PublicParameter) (sel : SelMem) (z : Address) :
    (Finset.univ.filter fun y ↦ y ∈ encTgt P sel z).card ≤ 2 ^ 96 := by
  by_cases h : ∃ K, EncCell P K z
  · obtain ⟨K, hK⟩ := h
    cases hd : encDigest sel K z with
    | none =>
      refine (card_filter_eq_zero_of_not _ fun y hy ↦ ?_).le.trans (Nat.zero_le _)
      obtain ⟨K', hK', hd'⟩ := hy
      rw [encCell_unique hK' hK, hd] at hd'
      cases hd'
    | some d =>
      refine card_filter_le_of_imp _ d fun y hy ↦ ?_
      obtain ⟨K', hK', hd'⟩ := hy
      rw [encCell_unique hK' hK, hd, Option.some.injEq] at hd'
      exact hd'.symm
  · refine (card_filter_eq_zero_of_not _ fun y hy ↦ ?_).le.trans (Nat.zero_le _)
    obtain ⟨K, hK, -⟩ := hy
    exact h ⟨K, hK⟩

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

/-- **An encoding cell has no structural target**: encoding tweaks address no position. -/
theorem structTgt_encCell {K : OtsKey} {z : Address} (h : EncCell P K z) :
    structTgt P ots fts sur v z = ∅ := by
  obtain ⟨m, c, hm, rfl⟩ := h
  have hl := length_encInput P K c hm
  rw [structTgt, unaddr_address (by omega)]
  have hpl : (m ++ bytesBE 4 c).length ≠ 2 * hashBytes + 38 := by
    have hb : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
    have := hashBytes_eq
    rw [List.length_append, hb, hm]
    omega
  have he : targets P (refTable P ots fts sur v)
      (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) (m ++ bytesBE 4 c)) = ∅ := by
    unfold targets
    rw [parseFields_tweakable _ _ _ hpl]
    simp only [refTable, referenceTable, HiddenBridge.encoding_positionAt K]
  ext y
  simp only [he, Set.mem_ofPred_eq, Finset.notMem_empty, Set.mem_empty_iff_false]

/-! ### The full event -/

variable {M : Type}

/-- The targets of a cell: structural, Enc (by the selection memory) and coverage. -/
def tgtE (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) {Sr : Type}
    (_W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) (z : Address) :
    Set DigestResponse :=
  structTgt P ots fts sur v z ∪ encTgt P m.2.2 z ∪ covTgt P root S ex m.2.1 z

/-- **The full QROM forgery event**: struct, Enc and coverage targets. -/
abbrev BadE (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type) :
    Set (RomReg Address DigestResponse (Finset Sr × (M × SelMem))) :=
  CellTargetBad (tgtE P ots fts sur v root S ex (Sr := Sr))

/-- **The fresh fraction of a cell** stays `2^-160 + coverFraction S`: a cell is an encoding
cell or has a structural target, not both. -/
theorem card_tgtE_div_le (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) {Sr : Type}
    (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) (z : Address)
    {inst : DecidablePred (· ∈ tgtE P ots fts sur v root S ex W m z)} :
    ((Finset.univ.filter fun y ↦ y ∈ tgtE P ots fts sur v root S ex W m z).card : ℝ≥0∞) /
        Fintype.card DigestResponse ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S := by
  classical
  let T : Set DigestResponse :=
    if ∃ K, EncCell P K z then encTgt P m.2.2 z else structTgt P ots fts sur v z
  have hT : (Finset.univ.filter fun y ↦ y ∈ T).card ≤ 2 ^ 96 := by
    by_cases h : ∃ K, EncCell P K z
    · simp only [T, h, ↓reduceIte]; exact card_encTgt_le P m.2.2 z
    · simp only [T, h, ↓reduceIte]; exact card_structTgt_le P ots fts sur v z
  have hsub := filter_sub (fun y ↦ y ∈ tgtE P ots fts sur v root S ex W m z)
    (fun y ↦ y ∈ T ∨ (Landed (outputView (out y)).1 ∧ KeptCovered S (outputKept (out y))))
    fun y hy ↦ by
      rcases hy with (hy | hy) | hy
      · by_cases h : ∃ K, EncCell P K z
        · obtain ⟨K, hK⟩ := h
          rw [structTgt_encCell P ots fts sur v hK] at hy
          exact absurd hy (Set.notMem_empty y)
        · exact Or.inl (by simp only [T, h, ↓reduceIte]; exact hy)
      · have h : ∃ K, EncCell P K z := by
          obtain ⟨K, hK, -⟩ := hy
          exact ⟨K, hK⟩
        exact Or.inl (by simp only [T, h, ↓reduceIte]; exact hy)
      · exact Or.inr hy.2.2
  rw [Finset.filter_or] at hsub
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (((Finset.univ.filter fun y ↦ y ∈ T).card : ℕ) : ℝ≥0∞) ≤ 2 ^ 96 := by
    exact_mod_cast hT
  calc _ ≤ (((Finset.univ.filter fun y ↦ y ∈ T).card : ℝ≥0∞) +
          (Finset.univ.filter fun y ↦ Landed (outputView (out y)).1 ∧
            KeptCovered S (outputKept (out y))).card) / Fintype.card DigestResponse :=
        ENNReal.div_le_div_right (by exact_mod_cast hcard) _
    _ = ((Finset.univ.filter fun y ↦ y ∈ T).card : ℝ≥0∞) /
          Fintype.card DigestResponse + coverFraction S := by
        rw [ENNReal.add_div, card_covers_div]
    _ ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S := by
        refine add_le_add ?_ le_rfl
        rw [card_digestResponse, ← two_pow_inv_eq]
        exact ENNReal.div_le_div_right h1 _

variable (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type)

theorem upClosed_badE (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) :
    UpClosed (slice (BadE P ots fts sur v root S ex Sr) W m) :=
  upClosed_slice_cellTargetBad W m

theorem labelFree_badE : _root_.Quantum.Xmss.Assembly.LabelFree DigestResponse Address Sr
    (M × SelMem) (BadE P ots fts sur v root S ex Sr) := fun _ _ _ _ _ ↦ Iff.rfl

theorem empty_not_mem_badE (m₀ : Finset Sr × (M × SelMem)) :
    (((_root_.Quantum.Database.empty, _root_.Quantum.Database.empty,
        _root_.Quantum.Database.empty), hwEmpty DigestResponse Address, m₀) :
      RomReg Address DigestResponse (Finset Sr × (M × SelMem))) ∉ BadE P ots fts sur v root S ex Sr :=
  not_mem_cellTargetBad_start _ m₀ fun _ _ h ↦ by
    simp [hwEmpty, _root_.Quantum.Database.empty] at h

theorem freshBound_badE (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) (t : ℕ) :
    FreshBound (slice (BadE P ots fts sur v root S ex Sr) W m) t
      ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S) :=
  freshBound_slice_cellTargetBad W m (fun z _ ↦ card_tgtE_div_le P ots fts sur v root S ex W m z) t

section bound

universe u w

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly

variable [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, u}} {Wf : QReg → Type w} {A : QReg}

/-- **The graded event bound for the full QROM forgery event** in runtime 2 with record ports. -/
theorem eventWeight_runtimeR_badE_le (m₀ : Finset Sr × (M × SelMem)) {q K : ℕ}
    (dR : HwRead DigestResponse Address (Finset Sr × (M × SelMem)) →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (dP : HwProg DigestResponse Address →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadE P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwReadKraus c r) σ) ≤
        potential (hwProjector (BadE P ots fts sur v root S ex Sr)) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadE P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwProgKraus c r) σ) ≤
        potential (hwProjector (BadE P ots fts sur v root S ex Sr)) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (recHwSpec DigestResponse Address Sr (M × SelMem)) Wf A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 0 else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 1 else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector (BadE P ots fts sur v root S ex Sr)) x
        (Matrix.kronecker ρ.matrix
          (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ≤
      (q * (6 * ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S)) ^ (2⁻¹ : ℝ) +
        (runtimeR m₀).totalWeight I (extWeight (hwCost dR dP)) x
          (Matrix.kronecker ρ.matrix
            (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h := eventWeight_runtimeR_le (BadE P ots fts sur v root S ex Sr)
    (labelFree_badE P ots fts sur v root S ex Sr) (upClosed_badE P ots fts sur v root S ex Sr) m₀
    (empty_not_mem_badE P ots fts sur v root S ex Sr m₀) (q := q) (K := K)
    (fun _ ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S) (fun _ _ ↦ eps_ne_top S)
    (fun _ _ W m ↦ freshBound_badE P ots fts sur v root S ex Sr W m _) dR dP hdR hdP I x hxq hxK ρ
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

end bound

/-! ### The win: an encoding match is an Enc hit -/

/-- The selection memory recording the honest selection of the key `K` at `f`: the selected
trial's cell and digest, `none` when the search fails. -/
noncomputable def honestSel (f : QueryImpl HashSpec Id) (K : OtsKey) (refMsg : HashInput) :
    Option (Address × Digest) :=
  (ReferenceChoice.selection f P K.1 K.2.1 K.2.2 refMsg).map fun pair ↦
    (address (Wots.encodingInput P K.1 K.2.1 K.2.2 refMsg pair.1), pack pair.2)

/-- **An encoding match is an Enc hit** when the memory records the honest selection of the key and
the digest oracle answers the queried encoding input. -/
theorem encTgt_of_match (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (sel : SelMem) (K : OtsKey) (refMsg : HashInput) (hrefMsg : refMsg.length = hashBytes)
    (hsel : sel K = honestSel P f K refMsg) (trace : List HashInput)
    (h : ReferenceChoice.EncodingMatch f P K.1 K.2.1 K.2.2 refMsg trace) :
    ∃ x ∈ trace, H (address x) ∈ encTgt P sel (address x) := by
  obtain ⟨msg, c, hm, hex, hmem, hout, -⟩ := h
  refine ⟨_, hmem, K, ⟨msg, c, hm, rfl⟩, ?_⟩
  have hl := length_encInput P K c hm
  have hfx := hf (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c) (hl.le.trans (by norm_num))
    fun h ↦ by have h2 : (66 : ℕ) = 112 := hl.symm.trans h; omega
  unfold encDigest
  rw [hsel, honestSel]
  unfold ReferenceChoice.exemptInput at hex
  unfold ReferenceChoice.target ReferenceChoice.word at hout
  cases hs : ReferenceChoice.selection f P K.1 K.2.1 K.2.2 refMsg with
  | none =>
    rw [hs] at hout
    simp only [Option.map_none, Option.getD_none] at hout ⊢
    rw [← hout, hfx]
  | some pair =>
    rw [hs] at hout hex
    simp only [Option.map_some, Option.getD_some] at hout hex ⊢
    have hne : address (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c) ≠
        address (Wots.encodingInput P K.1 K.2.1 K.2.2 refMsg pair.1) := fun he ↦ by
      have hl' := length_encInput P K pair.1 hrefMsg
      exact hex (congrArg some (address_inj (hl.le.trans (by norm_num))
        (hl'.le.trans (by norm_num)) he).symm)
    simp only [hne, ↓reduceIte]
    rw [← hout, hfx]

end leanSphincs.QuantumGame.Qrom.Assembly
