module

public import Proof.Qrom.Assembly.Graph
public import Proof.Quantum.Qrom.CellEvent
public import Proof.Quantum.Hybrid.Grade.RecordPorts
public import Proof.Quantum.Fibers.Price
public import Proof.GraphView.Cache

@[expose] public section

/-! # The QROM forgery event on the compressed database: one 256-bit digest per cell

The digest oracle is `H : Address → DigestResponse`, one XOR response of 256 bits per encoded input.
In a state of the hardwired register (`RomReg Address DigestResponse (Finset S × M)`, the register of
`Xmss.Assembly.runtimeR`) the event `Bad v sur S ex` holds when some recorded or hardwired cell `z`
has its value in its target (`CellTargetBad`), where each cell has at most two targets:

* **Struct** (`structTgt`): the target of the input `z` encodes in the reference table of the
  honest graph (`refTable`, `TargetAssignment.targets`): at a retained position the 160-bit
  truncation of the table value `v p` unless the input is the canonical one (`structTgt_cell`), at a
  pruned boundary position its surrogate. At most one digest: the fresh fraction is
  `2^96 / 2^256 = 2^-160` (`card_structTgt_le`), with no selection factor.
* **Cov** (`covTgt`): `z` is a message-digest cell of the public key (`DigestCell`) not exempted by
  the memory (`ex`, e.g. the cells of signed message/randomizer pairs), and its value lands with a
  kept view covered by the static disclosures `S` (`KeptCovered`): fraction exactly
  `coverFraction S` (`card_covers_div`).

The graded-bound hypotheses: every slice is upward closed, the empty start is outside, a fresh cell
enters with probability at most `ε = 2^-160 + coverFraction S` (`freshBound_bad`), and the event
does not read the record label (`labelFree_bad`), so the record ports are free. Hence the graded
event bound for runtime 2 with record ports (`eventWeight_runtimeR_bad_le`):
`(q √(6 (2^-160 + coverFraction S)) + √(classical cost))²`.
-/

open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment

variable [Params]

/-! ### The structural targets: the reference table of the honest graph -/

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

/-- The reference table of the honest graph at the table values `v`: at an active position its
canonical input and the truncation of its value, at a boundary position its surrogate with no
canonical input (`Graph.referenceTable`). -/
noncomputable def refTable : TargetAssignment.Table :=
  referenceTable P ots fts active (boundary sur) (labels sur v)

/-- The values hitting the fixed structural target of the cell `z`: the target of the input `z`
encodes in the reference table (`TargetAssignment.targets`, at most one digest, none at a canonical
input). -/
def structTgt (z : Address) : Set DigestResponse :=
  {y | truncateHash (out y) ∈ targets P (refTable P ots fts sur v) (unaddr z)}

noncomputable instance (z : Address) : DecidablePred (· ∈ structTgt P ots fts sur v z) :=
  fun y ↦ inferInstanceAs
    (Decidable (truncateHash (out y) ∈ targets P (refTable P ots fts sur v) (unaddr z)))

/-- An input has at most one target digest. -/
theorem targets_subsingleton (tab : TargetAssignment.Table) (x : HashInput) :
    ∃ d, ∀ d' ∈ targets P tab x, d' = d := by
  unfold targets
  split
  · exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · split
    · exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · rename_i entry _
      split
      · exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact ⟨entry.value, fun _ h ↦ Finset.mem_singleton.mp h⟩

/-- **The honest cell of a retained position has no structural target**: programming it is free. -/
theorem structTgt_cell (s : Act) : structTgt P ots fts sur v (cell P ots fts sur s v) = ∅ := by
  have hpl : ((canonicalGraphSlots ots fts (labels sur v) s.1).flatMap (bytesLE hashBytes)).length ≠
      2 * hashBytes + 38 := by
    rw [flatMap_digests_length, hashBytes_eq]
    have := length_slots ots fts (labels sur v) s.1
    omega
  have hx : unaddr (cell P ots fts sur s v) = canonicalGraphInput P ots fts s.1 (labels sur v) :=
    unaddr_address (length_input_le P ots fts sur s v)
  have he : targets P (refTable P ots fts sur v) (unaddr (cell P ots fts sur s v)) = ∅ := by
    rw [hx]
    exact canonical_input_excluded P _ _ (hashDomainFields s.1.domain) _ ⟨_, hpl, rfl⟩
      (referenceTable_active P ots fts active (boundary sur) (labels sur v) s.1 s.2) rfl
  ext y
  simp only [structTgt, he, Set.mem_ofPred_eq, Finset.notMem_empty, Set.mem_empty_iff_false]

/-- The message-digest cells of the public key `(P, root)`. -/
def DigestCell (root : Digest) (z : Address) : Prop :=
  ∃ m r, z = address (messageDigestInput P root m r)

/-- The values whose digest lands with a covered kept view. -/
def Covers (S : KeptDisclosures) (y : DigestResponse) : Prop :=
  Landed (outputView (out y)).1 ∧ KeptCovered S (outputKept (out y))

instance (S : KeptDisclosures) : DecidablePred (Covers S) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

variable {M : Type}

/-- The coverage target of a non-exempt message-digest cell. -/
def covTgt (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (m : M)
    (z : Address) : Set DigestResponse :=
  {y | DigestCell P root z ∧ ¬ ex m z ∧ Covers S y}

/-- The targets of a cell; the record label `T` of the memory is never read. -/
def tgt (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) {Sr : Type}
    (_W : Hw DigestResponse Address) (m : Finset Sr × M) (z : Address) : Set DigestResponse :=
  structTgt P ots fts sur v z ∪ covTgt P root S ex m.2 z

/-- **The QROM forgery event**: a recorded or hardwired cell in its target. -/
abbrev Bad (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type) :
    Set (RomReg Address DigestResponse (Finset Sr × M)) :=
  CellTargetBad (tgt P ots fts sur v root S ex (Sr := Sr))

/-! ### Fresh fractions -/


/-- Monotonicity of filters over a finite type. -/
theorem filter_sub {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : Finset.univ.filter p ⊆ Finset.univ.filter q :=
  Finset.monotone_filter_right _ fun a _ ↦ h a

/-- A predicate forcing one 160-bit truncation holds for at most `2^96` responses. -/
theorem card_filter_le_of_imp (p : DigestResponse → Prop) [DecidablePred p] (d : Digest)
    (h : ∀ y, p y → truncateHash (out y) = d) : (Finset.univ.filter p).card ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  calc _ ≤ Fintype.card Prefix.High :=
        Fintype.card_le_of_injective (fun y ↦ (splitHashOutput digestBits (out y.1)).2)
          fun y y' e ↦ Subtype.ext (out_injective (by
            rw [← Prefix.combine_split (out y.1), ← Prefix.combine_split (out y'.1), h _ y.2,
              h _ y'.2]
            exact congrArg (Prefix.combine d) e))
    _ = 2 ^ 96 := by
        rw [Fintype.card_bitVec, digestBits_eq]
        rfl

theorem card_filter_eq_zero_of_not (p : DigestResponse → Prop) [DecidablePred p]
    (h : ∀ y, ¬ p y) : (Finset.univ.filter p).card = 0 := by
  rw [Finset.filter_false_of_mem fun y _ ↦ h y, Finset.card_empty]

/-- **A fixed structural target**: at most `2^96` values. -/
theorem card_structTgt_le (z : Address) :
    (Finset.univ.filter fun y ↦ y ∈ structTgt P ots fts sur v z).card ≤ 2 ^ 96 := by
  obtain ⟨d, hd⟩ := targets_subsingleton P (refTable P ots fts sur v) (unaddr z)
  exact card_filter_le_of_imp _ d fun y hy ↦ hd _ hy

theorem out_bijective : Function.Bijective out := (bitsEquiv 256).symm.bijective

/-- **The coverage fraction of the responses** is exactly `coverFraction S`. -/
theorem card_covers_div (S : KeptDisclosures) :
    ((Finset.univ.filter fun y ↦ Landed (outputView (out y)).1 ∧
        KeptCovered S (outputKept (out y))).card : ℝ≥0∞) / Fintype.card DigestResponse =
      coverFraction S := by
  have hc : (Finset.univ.filter fun y ↦ Landed (outputView (out y)).1 ∧
      KeptCovered S (outputKept (out y))).card =
      (Finset.univ.filter fun o : HashOutput ↦ Landed (outputView o).1 ∧
        KeptCovered S (outputKept o)).card :=
    Finset.card_equiv (bitsEquiv 256).symm fun y ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  have hY : Fintype.card DigestResponse = Fintype.card HashOutput :=
    Fintype.card_congr (bitsEquiv 256).symm
  rw [hc, hY]
  exact freshFraction_eq_coverFraction S

theorem two_pow_inv_eq : (2 ^ 96 : ℝ≥0∞) / 2 ^ 256 = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [show (256 : ℕ) = 96 + 160 from rfl, pow_add, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (two_pow_ne_zero' _)) (Or.inl (two_pow_ne_top' _)), mul_comm,
    ← mul_assoc, ENNReal.mul_inv_cancel (two_pow_ne_zero' _) (two_pow_ne_top' _), one_mul]


/-- **The fresh fraction of a cell**: at most `2^-160` for its fixed target plus the coverage
fraction, for any decision procedure of the target. -/
theorem card_tgt_div_le (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) {Sr : Type}
    (W : Hw DigestResponse Address) (m : Finset Sr × M) (z : Address)
    {inst : DecidablePred (· ∈ tgt P ots fts sur v root S ex W m z)} :
    ((Finset.univ.filter fun y ↦ y ∈ tgt P ots fts sur v root S ex W m z).card : ℝ≥0∞) /
        Fintype.card DigestResponse ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S := by
  have hsub := filter_sub (fun y ↦ y ∈ tgt P ots fts sur v root S ex W m z)
    (fun y ↦ y ∈ structTgt P ots fts sur v z ∨
      (Landed (outputView (out y)).1 ∧ KeptCovered S (outputKept (out y))))
    fun y hy ↦ hy.elim Or.inl fun h ↦ Or.inr h.2.2
  rw [Finset.filter_or] at hsub
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (((Finset.univ.filter fun y ↦ y ∈ structTgt P ots fts sur v z).card : ℕ) :
      ℝ≥0∞) ≤ 2 ^ 96 := by exact_mod_cast card_structTgt_le P ots fts sur v z
  calc _ ≤ (((Finset.univ.filter fun y ↦ y ∈ structTgt P ots fts sur v z).card : ℝ≥0∞) +
          (Finset.univ.filter fun y ↦ Landed (outputView (out y)).1 ∧
            KeptCovered S (outputKept (out y))).card) / Fintype.card DigestResponse :=
        ENNReal.div_le_div_right (by exact_mod_cast hcard) _
    _ = ((Finset.univ.filter fun y ↦ y ∈ structTgt P ots fts sur v z).card : ℝ≥0∞) /
          Fintype.card DigestResponse + coverFraction S := by
        rw [ENNReal.add_div, card_covers_div]
    _ ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S := by
        refine add_le_add ?_ le_rfl
        rw [card_digestResponse, ← two_pow_inv_eq]
        exact ENNReal.div_le_div_right h1 _

/-! ### The graded-bound hypotheses -/

variable (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type)

theorem upClosed_bad (W : Hw DigestResponse Address) (m : Finset Sr × M) :
    UpClosed (slice (Bad P ots fts sur v root S ex Sr) W m) :=
  upClosed_slice_cellTargetBad W m

theorem labelFree_bad : _root_.Quantum.Xmss.Assembly.LabelFree DigestResponse Address Sr M
    (Bad P ots fts sur v root S ex Sr) := fun _ _ _ _ _ ↦ Iff.rfl

theorem empty_not_mem_bad (m₀ : Finset Sr × M) :
    (((_root_.Quantum.Database.empty, _root_.Quantum.Database.empty,
        _root_.Quantum.Database.empty), hwEmpty DigestResponse Address, m₀) :
      RomReg Address DigestResponse (Finset Sr × M)) ∉ Bad P ots fts sur v root S ex Sr :=
  not_mem_cellTargetBad_start _ m₀ fun _ _ h ↦ by
    simp [hwEmpty, _root_.Quantum.Database.empty] at h

theorem freshBound_bad (W : Hw DigestResponse Address) (m : Finset Sr × M) (t : ℕ) :
    FreshBound (slice (Bad P ots fts sur v root S ex Sr) W m) t
      ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S) :=
  freshBound_slice_cellTargetBad W m (fun z _ ↦ card_tgt_div_le P ots fts sur v root S ex W m z) t

theorem eps_ne_top : (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S ≠ ⊤ := by
  refine ENNReal.add_ne_top.mpr ⟨by simp, ?_⟩
  unfold coverFraction
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (two_pow_ne_zero' _)

/-! ### The graded event bound of runtime 2 -/

section bound

universe u w

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly

variable [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, u}} {Wf : QReg → Type w} {A : QReg}

/-- **The graded event bound for the QROM forgery event** in runtime 2 with record ports: after
`q` quantum calls and `K` classical calls (reads, programs and records) the event weight is at most
`(q √(6 (2^-160 + coverFraction S)) + √(classical cost))²`. The record ports cost nothing; the read
and program costs `dR`, `dP` are the caller's. -/
theorem eventWeight_runtimeR_bad_le (m₀ : Finset Sr × M) {q K : ℕ}
    (dR : HwRead DigestResponse Address (Finset Sr × M) →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × M))
        (Unit × HwReg DigestResponse Address (Finset Sr × M)) ℂ → ℝ≥0∞)
    (dP : HwProg DigestResponse Address → Matrix (Unit × HwReg DigestResponse Address (Finset Sr × M))
      (Unit × HwReg DigestResponse Address (Finset Sr × M)) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (Bad P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwReadKraus c r) σ) ≤
        potential (hwProjector (Bad P ots fts sur v root S ex Sr)) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (Bad P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwProgKraus c r) σ) ≤
        potential (hwProjector (Bad P ots fts sur v root S ex Sr)) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (recHwSpec DigestResponse Address Sr M) Wf A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × M) (recSpec Sr M) i then 0
        else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × M) (recSpec Sr M) i then 1
        else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector (Bad P ots fts sur v root S ex Sr)) x
        (Matrix.kronecker ρ.matrix
          (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ≤
      (q * (6 * ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S)) ^ (2⁻¹ : ℝ) +
        (runtimeR m₀).totalWeight I (extWeight (hwCost dR dP)) x
          (Matrix.kronecker ρ.matrix
            (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h := eventWeight_runtimeR_le (Bad P ots fts sur v root S ex Sr)
    (labelFree_bad P ots fts sur v root S ex Sr) (upClosed_bad P ots fts sur v root S ex Sr) m₀
    (empty_not_mem_bad P ots fts sur v root S ex Sr m₀) (q := q) (K := K)
    (fun _ ↦ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S) (fun _ _ ↦ eps_ne_top S)
    (fun _ _ W m ↦ freshBound_bad P ots fts sur v root S ex Sr W m _) dR dP hdR hdP I x hxq hxK ρ
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

end bound

end leanSphincs.QuantumGame.Qrom.Assembly
