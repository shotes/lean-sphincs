module

public import Proof.Qrom.Assembly.JudgeTarget
public import Proof.Classification.Fors

@[expose] public section

/-! # Top-down reading of the verifier against the reference labels

The verifier's run is read against the labels of the honest graph at the table values `v`, not
against an honest structure computed from the function it is run on. A **world** (`JWorld`) relates
a register `s`, the function `fA` the verifier reads (`Held`: the register holds the cell of every
read and `fA` answers its value) and a reference function `fG = out ∘ G ∘ address` with `G` the table
values on the honest cells:

* every hardwired cell is an honest cell holding its table value;
* at the reads of the verifier trace `tr` off the honest cells the register holds the values of `G`.

`agree_of_held`: a held read at a hardwired honest cell (installed rows are hardwired) or off the honest cells answers as `fG`.
`merkle_td`: a Merkle fold whose result is the label of its top position, with every position on
the path retained or a boundary and every read held, is a hit of `BadJ`, or starts at the label of
its bottom position with every read answering as `fG`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment

variable [Params] [ShakeTable]

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

/-- The 160-bit label of a position. -/
noncomputable def lbl (c : Position) : Digest := truncateHash (labels sur v c)

/-- A position with a reference entry: retained, or a boundary with its surrogate. -/
def AB (c : Position) : Prop := active c ∨ ∃ d, boundary sur c = some d

variable {M : Type}

/-- A read of the verifier trace `tr` held in the register: short, not 112 bytes, and `fA` answers
the held value. -/
def Held (tr : List HashInput) (s : RomReg Address DigestResponse M) (fA : QueryImpl HashSpec Id)
    (x : HashInput) : Prop :=
  x ∈ tr ∧ x.length ≤ 842 ∧ x.length ≠ 112 ∧ ∃ y, unionH s (address x) = some y ∧ fA x = out y

/-- **The world**: hardwired cells are honest cells with their table values, the register holds
the values of `G` off the honest cells, and `fG` reads `G`. -/
structure JWorld (hard : Address → Prop) (tr : List HashInput) (s : RomReg Address DigestResponse M)
    (fG : QueryImpl HashSpec Id) (G : Address → DigestResponse) : Prop where
  hd : ∀ z, hard z → s.2.1.1 z ≠ none
  hw : ∀ z y, s.2.1.1 z = some y → ∃ t : Act, z = cell P ots fts sur t v ∧ y = v t
  cellG : ∀ t : Act, G (cell P ots fts sur t v) = v t
  offG : ∀ x ∈ tr, ∀ y, (∀ t : Act, address x ≠ cell P ots fts sur t v) →
    unionH s (address x) = some y → y = G (address x)
  fG_eq : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → fG x = out (G (address x))

variable {P ots fts sur v} {hard : Address → Prop} {tr : List HashInput}

/-- **A held read answers as `fG`** unless its cell is an unhardwired honest cell. -/
theorem agree_of_held {s : RomReg Address DigestResponse M} {fA fG : QueryImpl HashSpec Id}
    {G : Address → DigestResponse} (hW : JWorld P ots fts sur v hard tr s fG G) {x : HashInput}
    (hx : Held tr s fA x)
    (hc : ∀ t : Act, address x = cell P ots fts sur t v → s.2.1.1 (address x) ≠ none) :
    fA x = fG x := by
  obtain ⟨hmem, hl, h128, y, hy, hf⟩ := hx
  rw [hf, hW.fG_eq x hl h128]
  by_cases hcell : ∃ t : Act, address x = cell P ots fts sur t v
  · obtain ⟨t, ht⟩ := hcell
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp (hc t ht)
    have hu : unionH s (address x) = some y' := by
      rw [unionH_apply, hy']; rfl
    rw [hu] at hy
    obtain ⟨t', ht', rfl⟩ := hW.hw _ _ hy'
    cases Option.some.inj hy
    rw [ht', hW.cellG]
  · push Not at hcell
    rw [hW.offG x hmem y hcell hy]

/-- A hardwired canonical read answers as `fG`. -/
theorem agree_of_canonical {s : RomReg Address DigestResponse M} {fA fG : QueryImpl HashSpec Id}
    {G : Address → DigestResponse} (hW : JWorld P ots fts sur v hard tr s fG G) {x : HashInput}
    (hx : Held tr s fA x) {t : Act} (hxt : x = input P ots fts sur t v)
    (hhw : hard (cell P ots fts sur t v)) : fA x = fG x := by
  refine agree_of_held hW hx fun t' ht' ↦ ?_
  have : address x = cell P ots fts sur t v := by rw [hxt]; rfl
  rw [this]
  exact hW.hd _ hhw

theorem nodePayload_eq_flatMap (a b : Digest) :
    nodePayload a b = [a, b].flatMap (bytesLE hashBytes) := by
  erw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

theorem length_orderedPayload (bit : Bool) (a b : Digest) :
    (orderedPayload bit a b).length = 2 * hashBytes := by
  cases bit <;> simp only [orderedPayload, nodePayload] <;>
    erw [List.length_append, bytesLE_length, bytesLE_length] <;> omega

theorem div_two_pow_succ_bit (index k : ℕ) :
    index / 2 ^ k = 2 * (index / 2 ^ (k + 1)) + (if index.testBit k then 1 else 0) := by
  have h1 : index / 2 ^ (k + 1) = index / 2 ^ k / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have h2 : (index / 2 ^ k) % 2 = if index.testBit k then 1 else 0 := by
    have hx : (index / 2 ^ k).testBit 0 = index.testBit k := by
      simpa only [Nat.zero_add] using (Nat.testBit_add index 0 k).symm
    split_ifs with hb
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (hx.trans hb)
    · exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr (by rw [hx]; simpa using hb)
  rw [h1, ← h2]
  omega

variable {root : Digest} {S : KeptDisclosures} {ex : Address → Prop} {sel : SelMem}
  {static : Address → Prop}

/-- **Top-down Merkle fold.** `pos l j` is the position of the node at level `l ≥ 1` and index
`j`, `child l j` the position at level `l` (bottom positions at `l = 0`); `pos` carries the fold's
domains and the canonical slots of a retained node are the labels of its two children. -/
theorem merkle_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (domain : ℕ → ℕ → HashDomain) (index : ℕ) (path : ℕ → Digest) (value : Digest)
    (pos child : ℕ → ℕ → Position) (L : ℕ)
    (hchildpos : ∀ l ≤ L, 0 < l → child l (index / 2 ^ l) = pos l (index / 2 ^ l))
    (hdom : ∀ l < L, (pos (l + 1) (index / 2 ^ (l + 1))).domain =
      domain (l + 1) (index / 2 ^ (l + 1)))
    (hslot : ∀ l < L, active (pos (l + 1) (index / 2 ^ (l + 1))) →
      canonicalGraphSlots ots fts (labels sur v) (pos (l + 1) (index / 2 ^ (l + 1))) =
        [lbl sur v (child l (2 * (index / 2 ^ (l + 1)))),
          lbl sur v (child l (2 * (index / 2 ^ (l + 1)) + 1))])
    (hchild : ∀ l < L, active (pos (l + 1) (index / 2 ^ (l + 1))) →
      AB sur (child l (2 * (index / 2 ^ (l + 1)))) ∧
        AB sur (child l (2 * (index / 2 ^ (l + 1)) + 1))) :
    ∀ levels ≤ L,
      merkleValue fA P domain index path value levels = lbl sur v (child levels (index / 2 ^ levels)) →
      AB sur (child levels (index / 2 ^ levels)) →
      (∀ x ∈ queriedInputs fA (merkleFold P domain index path levels value), Held tr s fA x) →
      s ∈ BadH P ots fts sur v root S ex sel hard static ∨
        (value = lbl sur v (child 0 index) ∧ AB sur (child 0 index) ∧
          ∀ x ∈ queriedInputs fA (merkleFold P domain index path levels value), fA x = fG x) := by
  intro levels
  induction levels with
  | zero =>
    intro _ hval hab _
    refine Or.inr ⟨by simpa using hval, by simpa using hab, fun x hx ↦ ?_⟩
    simp [merkleFold] at hx
  | succ k ih =>
    intro hkL hval hab hheld
    have hmem : merkleInput fA P domain index path value k ∈
        queriedInputs fA (merkleFold P domain index path (k + 1) value) :=
      merkleInput_mem fA P domain index path value (k + 1) k (Nat.lt_succ_self k)
    obtain ⟨-, hl, h128, y, hy, hfy⟩ := hheld _ hmem
    set j := index / 2 ^ (k + 1) with hj
    have hx : merkleInput fA P domain index path value k = tweakableHashInput P (pos (k + 1) j).domain
        (orderedPayload (index.testBit k) (merkleValue fA P domain index path value k) (path k)) := by
      rw [hj, hdom k (by omega)]; rfl
    rw [merkleValue_succ, hfy, hchildpos _ hkL (Nat.succ_pos k)] at hval
    rw [hchildpos _ hkL (Nat.succ_pos k)] at hab
    rw [hx] at hl hy
    rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
        (static := static) s (pos (k + 1) j) _
        (by rw [length_orderedPayload]; omega) hl hy hval hab with hbad | ⟨ht, hcan, hhw⟩
    · exact Or.inl hbad
    have hpl := payload_eq_of_input ht hcan
    rw [hj, hslot k (by omega) ht, ← hj] at hpl
    have hbit := div_two_pow_succ_bit index k
    rw [← hj] at hbit
    have hcur : merkleValue fA P domain index path value k = lbl sur v (child k (index / 2 ^ k)) := by
      rw [hbit]
      cases hb : index.testBit k
      · rw [hb, orderedPayload, ite_eq_right (by simp), nodePayload_eq_flatMap] at hpl
        have := flatMap_bytesLE_injective hpl
        simp only [List.cons.injEq] at this
        simpa using this.1
      · rw [hb, orderedPayload, ite_eq_left rfl, nodePayload_eq_flatMap] at hpl
        have := flatMap_bytesLE_injective hpl
        simp only [List.cons.injEq] at this
        simpa using this.2.1
    have habk : AB sur (child k (index / 2 ^ k)) := by
      rw [hbit]
      obtain ⟨h0, h1⟩ := hchild k (by omega) ht
      cases index.testBit k <;> simpa
    have hheldk : ∀ x ∈ queriedInputs fA (merkleFold P domain index path k value), Held tr s fA x :=
      fun x hx' ↦ hheld x (by
        rw [merkleFold, queriedInputs_bind, List.mem_append]; exact Or.inl hx')
    rcases ih (by omega) hcur habk hheldk with hbad | ⟨hv, hab0, hagree⟩
    · exact Or.inl hbad
    refine Or.inr ⟨hv, hab0, fun x hx' ↦ ?_⟩
    rw [merkleFold, queriedInputs_bind, List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact hagree x hx'
    · rw [queriedInputs_tweakableHash, List.mem_singleton] at hx'
      have hxe : x = merkleInput fA P domain index path value k := by
        rw [hx']; rfl
      subst hxe
      refine agree_of_canonical hW (hheld _ hmem) (t := ⟨pos (k + 1) j, ht⟩) ?_ hhw
      rw [hx, hcan]

end leanSphincs.QuantumGame.Qrom.Assembly

end
