module

public import Proof.Qrom.Assembly.SelectionCostGrowth

@[expose] public section

/-! # The selection-monotone forgery event

EventEnc's Enc target `encTgt` gives the cells of an unselected key the dummy digest
`pack dummyWord` and, once the key is selected at the cell `c` with digest `d`, the digest `d` off
`c`. A selection therefore *removes* the dummy target: reading an accepted trial moves states out
of `BadE` (the read cell itself loses its dummy target), and such two-sided moves cost a full
acceptance rate per read in the refined read cost. The event here keeps the dummy target on every
encoding cell (`dumTgt`), so a selection only adds targets:

* **The event** `BadS = BadE ∪ dummy hits` (`tgtS`, `badE_subset_badS`): every `BadE` state is in
  `BadS`, so an event bound for `BadS` bounds the forgery event.
* **Fresh fraction** `2^-160 + coverFraction S + 2^-160` (`card_tgtS_div_le`): one more digest.
* **An encoding cell** has at most two digests in its target, `2 · 2^96` values
  (`card_tgtS_encCell_le`): it has no structural target (`structTgt_encCell`) and is no
  message-digest cell (`not_digestCell_of_encCell`), so no coverage target.
* **The graded event bound** of runtime 2 for `BadS` (`eventWeight_runtimeR_badS_le`).
-/

open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment
  TargetSum

variable [Params]

/-- **The dummy target** of an encoding cell: the values truncating to the dummy digest. -/
def dumTgt (P : PublicParameter) (z : Address) : Set DigestResponse :=
  {y | (∃ K, EncCell P K z) ∧ truncateHash (out y) = pack ReferenceChoice.dummyWord}

/-- **An encoding cell is no message-digest cell.** -/
theorem not_digestCell_of_encCell {P : PublicParameter} {K : OtsKey} {z : Address} (root : Digest)
    (h : EncCell P K z) : ¬ DigestCell P root z := by
  rintro ⟨m, r, hz⟩
  obtain ⟨msg, c, hm, rfl⟩ := h
  have hl := length_encInput P K c hm
  have hd : (messageDigestInput P root m r).length = 3 * hashBytes + 60 :=
    messageDigestInput_length' P root m r
  have := hashBytes_eq
  have e := address_inj (hl.le.trans (by norm_num)) (by omega) hz
  refine messageDigestInput_ne_tweakable P P root m r _ _ ?_ e.symm
  have hb : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
  rw [List.length_append, hb, hm]
  omega

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

variable {M : Type} (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop)

/-- **The selection-monotone targets**: EventEnc's targets and the dummy target. -/
def tgtS {Sr : Type} (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem))
    (z : Address) : Set DigestResponse :=
  tgtE P ots fts sur v root S ex W m z ∪ dumTgt P z

/-- **The selection-monotone event**: a recorded or hardwired cell in its `tgtS` target. -/
abbrev BadS (Sr : Type) : Set (RomReg Address DigestResponse (Finset Sr × (M × SelMem))) :=
  CellTargetBad (tgtS P ots fts sur v root S ex (Sr := Sr))

/-- **The forgery event is inside `BadS`.** -/
theorem badE_subset_badS (Sr : Type) :
    BadE P ots fts sur v root S ex Sr ⊆ BadS P ots fts sur v root S ex Sr :=
  fun _ ⟨x, y, hxy, hy⟩ ↦ ⟨x, y, hxy, Or.inl hy⟩

/-- A finite set of elements satisfying `q` is inside the filter of `q`. -/
theorem subset_univ_filter {α : Type*} [Fintype α] {B : Finset α} {q : α → Prop}
    [DecidablePred q] (h : ∀ a ∈ B, q a) : B ⊆ Finset.univ.filter q :=
  fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, h a ha⟩

/-- On an encoding cell a `tgtS` value is an Enc value or a dummy hit. -/
theorem mem_tgtS_encCell {Sr : Type} {K : OtsKey} {z : Address} (hz : EncCell P K z)
    {W : Hw DigestResponse Address} {m : Finset Sr × (M × SelMem)} {y : DigestResponse}
    (hy : y ∈ tgtS P ots fts sur v root S ex W m z) :
    y ∈ encTgt P m.2.2 z ∨ truncateHash (out y) = pack ReferenceChoice.dummyWord := by
  rcases hy with ((h | h) | h) | h
  · rw [structTgt_encCell P ots fts sur v hz] at h
    exact absurd h (Set.notMem_empty y)
  · exact .inl h
  · exact absurd h.1 (not_digestCell_of_encCell root hz)
  · exact .inr h.2

/-- **An encoding cell has at most two target digests**: at most `2 · 2^96` values. -/
theorem card_tgtS_encCell_le {Sr : Type} {K : OtsKey} {z : Address} (hz : EncCell P K z)
    (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) (B : Finset DigestResponse)
    (hB : ∀ y ∈ B, y ∈ tgtS P ots fts sur v root S ex W m z) : B.card ≤ 2 * 2 ^ 96 := by
  classical
  have hsub := subset_univ_filter (q := fun y ↦
      y ∈ encTgt P m.2.2 z ∨ truncateHash (out y) = pack ReferenceChoice.dummyWord)
    fun y hy ↦ mem_tgtS_encCell P ots fts sur v root S ex hz (hB y hy)
  rw [Finset.filter_or] at hsub
  calc B.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 ^ 96 + 2 ^ 96 := Nat.add_le_add (card_encTgt_le P m.2.2 z)
        (card_filter_le_of_imp _ _ fun _ h ↦ h)
    _ = 2 * 2 ^ 96 := by ring

/-- **The fresh fraction of `BadS`**: `2^-160 + coverFraction S + 2^-160`. -/
theorem card_tgtS_div_le {Sr : Type} (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem))
    (z : Address) {inst : DecidablePred (· ∈ tgtS P ots fts sur v root S ex W m z)} :
    ((Finset.univ.filter fun y ↦ y ∈ tgtS P ots fts sur v root S ex W m z).card : ℝ≥0∞) /
        Fintype.card DigestResponse ≤
      (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  classical
  have hsub := filter_sub (fun y ↦ y ∈ tgtS P ots fts sur v root S ex W m z)
    (fun y ↦ y ∈ tgtE P ots fts sur v root S ex W m z ∨
      truncateHash (out y) = pack ReferenceChoice.dummyWord)
    fun y hy ↦ by
      rcases hy with h | h
      · exact .inl h
      · exact .inr h.2
  rw [Finset.filter_or] at hsub
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (((Finset.univ.filter fun y ↦
      truncateHash (out y) = pack ReferenceChoice.dummyWord).card : ℕ) : ℝ≥0∞) ≤ 2 ^ 96 := by
    exact_mod_cast card_filter_le_of_imp _ _ fun _ h ↦ h
  calc _ ≤ (((Finset.univ.filter fun y ↦ y ∈ tgtE P ots fts sur v root S ex W m z).card : ℝ≥0∞) +
          (Finset.univ.filter fun y ↦
            truncateHash (out y) = pack ReferenceChoice.dummyWord).card) /
            Fintype.card DigestResponse :=
        ENNReal.div_le_div_right (by exact_mod_cast hcard) _
    _ = ((Finset.univ.filter fun y ↦ y ∈ tgtE P ots fts sur v root S ex W m z).card : ℝ≥0∞) /
          Fintype.card DigestResponse +
        ((Finset.univ.filter fun y ↦
            truncateHash (out y) = pack ReferenceChoice.dummyWord).card : ℝ≥0∞) /
          Fintype.card DigestResponse := ENNReal.add_div
    _ ≤ _ := by
        refine add_le_add (card_tgtE_div_le P ots fts sur v root S ex W m z) ?_
        rw [card_digestResponse, ← two_pow_inv_eq]
        exact ENNReal.div_le_div_right h1 _

theorem epsS_ne_top : (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨eps_ne_top S, ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)⟩

variable (Sr : Type)

theorem upClosed_badS (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) :
    UpClosed (slice (BadS P ots fts sur v root S ex Sr) W m) :=
  upClosed_slice_cellTargetBad W m

theorem labelFree_badS : _root_.Quantum.Xmss.Assembly.LabelFree DigestResponse Address Sr
    (M × SelMem) (BadS P ots fts sur v root S ex Sr) := fun _ _ _ _ _ ↦ Iff.rfl

theorem empty_not_mem_badS (m₀ : Finset Sr × (M × SelMem)) :
    (((_root_.Quantum.Database.empty, _root_.Quantum.Database.empty,
        _root_.Quantum.Database.empty), hwEmpty DigestResponse Address, m₀) :
      RomReg Address DigestResponse (Finset Sr × (M × SelMem))) ∉
        BadS P ots fts sur v root S ex Sr :=
  not_mem_cellTargetBad_start _ m₀ fun _ _ h ↦ by
    simp [hwEmpty, _root_.Quantum.Database.empty] at h

theorem freshBound_badS (W : Hw DigestResponse Address) (m : Finset Sr × (M × SelMem)) (t : ℕ) :
    FreshBound (slice (BadS P ots fts sur v root S ex Sr) W m) t
      ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹) :=
  freshBound_slice_cellTargetBad W m (fun z _ ↦ card_tgtS_div_le P ots fts sur v root S ex W m z) t

section bound

universe u w

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly

variable [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, u}} {Wf : QReg → Type w} {A : QReg}

/-- **The graded event bound for the selection-monotone event** in runtime 2 with record ports, at
the fresh fraction `2^-160 + coverFraction S + 2^-160`. -/
theorem eventWeight_runtimeR_badS_le (m₀ : Finset Sr × (M × SelMem)) {q K : ℕ}
    (dR : HwRead DigestResponse Address (Finset Sr × (M × SelMem)) →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (dP : HwProg DigestResponse Address →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadS P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwReadKraus c r) σ) ≤
        potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadS P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwProgKraus c r) σ) ≤
        potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (recHwSpec DigestResponse Address Sr (M × SelMem)) Wf A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 0 else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 1 else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector (BadS P ots fts sur v root S ex Sr)) x
        (Matrix.kronecker ρ.matrix
          (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ≤
      (q * (6 * ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ) +
        (runtimeR m₀).totalWeight I (extWeight (hwCost dR dP)) x
          (Matrix.kronecker ρ.matrix
            (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h := eventWeight_runtimeR_le (BadS P ots fts sur v root S ex Sr)
    (labelFree_badS P ots fts sur v root S ex Sr) (upClosed_badS P ots fts sur v root S ex Sr) m₀
    (empty_not_mem_badS P ots fts sur v root S ex Sr m₀) (q := q) (K := K)
    (fun _ ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹)
    (fun _ _ ↦ epsS_ne_top S) (fun _ _ W m ↦ freshBound_badS P ots fts sur v root S ex Sr W m _)
    dR dP hdR hdP I x hxq hxK ρ
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

end bound

end leanSphincs.QuantumGame.Qrom.Assembly

end
