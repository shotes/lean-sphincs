module

public import Proof.Qrom.Assembly.SelectionCostEvent

@[expose] public section

/-! # The judge's event: structural, coverage, encoding and label targets

`tgtH` extends the QROM forgery targets by **label targets** (`labTgtH`): at the honest cell
`cell t v` of a retained position `t` outside the installed rows `hard`, the values whose truncation
is the label of `t`. Every cell has at most one structural, one encoding and one label digest, so
the fresh fraction stays `3 · 2^-160` plus the coverage fraction (`card_labTgtH_le`). The target
reads neither the hardwired cells nor the memory.

The encoding targets use a *static* selection memory `sel` (one honest selection per key, read
from a fixed table of honest trials), not the signer's memory, and are dropped on the static trial
cells `static`; coverage is dropped on the exempt digest cells `ex`.

`step_hit` is the one-step top-down rule: a held read at a tweak of a position with a reference
entry (retained or boundary) whose answer truncates to the label of that position is a hit of
`BadH`, unless it is the canonical input of a retained position whose cell is installed.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment

variable [Params]

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

/-- **The label target** of an honest cell outside the installed rows `hard`: the values truncating
to its label. -/
def labTgtH (hard : Address → Prop) (z : Address) : Set DigestResponse :=
  {y | ¬hard z ∧ ∃ t : Act, z = cell P ots fts sur t v ∧
    truncateHash (out y) = truncateHash (out (v t))}

open Classical in
noncomputable instance (hard : Address → Prop) (z : Address) :
    DecidablePred (· ∈ labTgtH P ots fts sur v hard z) := fun _ ↦ Classical.propDecidable _

variable (root : Digest) (S : KeptDisclosures) (ex : Address → Prop) (sel : SelMem)
  (hard static : Address → Prop)

/-- **The judge's targets**: structural, coverage off the exempt digest cells, the static encoding
targets off the static trial cells, and the label targets off the installed rows. -/
def tgtH (z : Address) : Set DigestResponse :=
  structTgt P ots fts sur v z ∪ {y | DigestCell P root z ∧ ¬ex z ∧ Covers S y} ∪
    {y | ¬static z ∧ y ∈ encTgt P sel z} ∪ labTgtH P ots fts sur v hard z

/-- **The judge's event**: a recorded or hardwired cell in its `tgtH` target. -/
abbrev BadH {M : Type} : Set (RomReg Address DigestResponse M) :=
  CellTargetBad (fun (_ : Hw DigestResponse Address) (_ : M) z ↦
    tgtH P ots fts sur v root S ex sel hard static z)

/-- A label target has one digest: at most `2^96` values. -/
theorem card_labTgtH_le (z : Address) :
    (Finset.univ.filter fun y ↦ y ∈ labTgtH P ots fts sur v hard z).card ≤ 2 ^ 96 := by
  classical
  by_cases h : ∃ t : Act, z = cell P ots fts sur t v
  · obtain ⟨t, rfl⟩ := h
    refine card_filter_le_of_imp _ (truncateHash (out (v t))) fun y hy ↦ ?_
    obtain ⟨-, t', ht', hy⟩ := hy
    rw [eq_of_cell_eq ht']
    exact hy
  · refine (card_filter_eq_zero_of_not _ fun y hy ↦ ?_).le.trans (Nat.zero_le _)
    obtain ⟨-, t, ht, -⟩ := hy
    exact h ⟨t, ht⟩

variable {P ots fts sur v root S ex sel hard static} {M : Type}

theorem mem_badH_of_struct {s : RomReg Address DigestResponse M} {z : Address} {y : DigestResponse}
    (hy : unionH s z = some y) (h : y ∈ structTgt P ots fts sur v z) :
    s ∈ BadH P ots fts sur v root S ex sel hard static :=
  ⟨z, y, hy, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ h))⟩

theorem mem_badH_of_cov {s : RomReg Address DigestResponse M} {z : Address} {y : DigestResponse}
    (hy : unionH s z = some y) (hz : DigestCell P root z) (hex : ¬ex z) (h : Covers S y) :
    s ∈ BadH P ots fts sur v root S ex sel hard static :=
  ⟨z, y, hy, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨hz, hex, h⟩))⟩

theorem mem_badH_of_enc {s : RomReg Address DigestResponse M} {z : Address} {y : DigestResponse}
    (hy : unionH s z = some y) (hst : ¬static z) (h : y ∈ encTgt P sel z) :
    s ∈ BadH P ots fts sur v root S ex sel hard static :=
  ⟨z, y, hy, Set.mem_union_left _ (Set.mem_union_right _ ⟨hst, h⟩)⟩

theorem mem_badH_of_lab {s : RomReg Address DigestResponse M} {z : Address} {y : DigestResponse}
    (hy : unionH s z = some y) (h : y ∈ labTgtH P ots fts sur v hard z) :
    s ∈ BadH P ots fts sur v root S ex sel hard static :=
  ⟨z, y, hy, Set.mem_union_right _ h⟩

/-- **The one-step top-down rule.** A held read at a tweak of a position `t` with a reference
entry, answering the label of `t`, is a hit, or the canonical input of a retained `t` at an
installed cell. -/
theorem step_hit (s : RomReg Address DigestResponse M) (t : Position) (pl : HashInput)
    (hpl : pl.length ≠ 2 * hashBytes + 38)
    (hlen : (tweakableHashInput P t.domain pl).length ≤ 842) {y : DigestResponse}
    (hy : unionH s (address (tweakableHashInput P t.domain pl)) = some y)
    (hval : truncateHash (out y) = truncateHash (labels sur v t))
    (hab : active t ∨ ∃ d, boundary sur t = some d) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      ∃ ht : active t, tweakableHashInput P t.domain pl = input P ots fts sur ⟨t, ht⟩ v ∧
        hard (cell P ots fts sur ⟨t, ht⟩ v) := by
  by_cases hc : ∃ ht : active t, tweakableHashInput P t.domain pl = input P ots fts sur ⟨t, ht⟩ v
  · obtain ⟨ht, hx⟩ := hc
    by_cases hw : hard (cell P ots fts sur ⟨t, ht⟩ v)
    · exact Or.inr ⟨ht, hx, hw⟩
    · left
      have hz : address (tweakableHashInput P t.domain pl) = cell P ots fts sur ⟨t, ht⟩ v := by
        rw [hx]; rfl
      refine mem_badH_of_lab hy ⟨hz ▸ hw, ⟨t, ht⟩, hz, ?_⟩
      rw [hval]
      exact congrArg truncateHash (labels_active sur v ⟨t, ht⟩)
  · left
    refine mem_badH_of_struct hy ?_
    show truncateHash (out y) ∈ targets P (refTable P ots fts sur v)
      (unaddr (address (tweakableHashInput P t.domain pl)))
    rw [unaddr_address hlen]
    unfold refTable
    rcases hab with ht | ⟨d, hd⟩
    · rw [targets_at_entry P _ t.domain pl hpl _
        (referenceTable_active P ots fts active (boundary sur) (labels sur v) t ht)]
      have hne : ¬(some (canonicalGraphInput P ots fts t (labels sur v)) =
          some (tweakableHashInput P t.domain pl)) := fun he ↦
        hc ⟨ht, (Option.some.inj he).symm⟩
      rw [ite_eq_right hne, hval]
      exact Finset.mem_singleton_self _
    · have hna := boundary_inactive sur t d hd
      rw [targets_at_entry P _ t.domain pl hpl _
        (referenceTable_boundary P ots fts active (boundary sur) (labels sur v) t hna d hd)]
      have hne : ¬((none : Option HashInput) = some (tweakableHashInput P t.domain pl)) :=
        fun he ↦ by cases he
      rw [ite_eq_right hne, hval, Finset.mem_singleton]
      unfold labels
      rw [dite_eq_right hna]
      exact initialLabels_boundary sur t d hd

/-- In the hardwired case the payload is the canonical one. -/
theorem payload_eq_of_input {t : Position} (ht : active t) {pl : HashInput}
    (hx : tweakableHashInput P t.domain pl = input P ots fts sur ⟨t, ht⟩ v) :
    pl = (canonicalGraphSlots ots fts (labels sur v) t).flatMap (bytesLE hashBytes) :=
  (tweakableInput_injective hx).2.2

end leanSphincs.QuantumGame.Qrom.Assembly

end
