module

public import Proof.Quantum.Selection.Good
public import Proof.Scheme.Lemmas

@[expose] public section

/-!
# The active WOTS+C keys

The keys on the paths of the kept instances (`activeKeys`). A table is good exactly when every active
key is good for what it signs (`wotsGood_iff`). At layer `lay` the key of an index depends only on
`idx / 2^heightBelow lay`, so a layer has at most `2^(r − heightBelow lay)` active keys and there are at
most `keyBound = Σ_{j < d} 2^(r − low · j)` in all (`card_activeKeys_le`): `2^30 + 2^25 + 2^20` for the
automated key and `2^20 + 2^15 + 2^10` for the standard key.
-/

open Finset

namespace leanSphincs.Quantum.Selection

variable [Params]

open Security Concrete

/-- The keys on the paths of the kept instances. -/
def activeKeys : Finset OtsKey :=
  univ.biUnion fun lay : Layer => (univ.filter Landed).image fun index => keyAt index lay

/-- The bound on the active keys: `Σ_{j < d} 2^(r − low · j)`. -/
def keyBound : Nat := ∑ j ∈ range numLayers, 2 ^ (subtreeHeight - lowerHeight * j)

theorem mem_activeKeys {key : OtsKey} :
    key ∈ activeKeys ↔ ∃ index : Index, Landed index ∧ keyAt index key.1 = key := by
  simp only [activeKeys, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
  constructor
  · rintro ⟨lay, index, hl, rfl⟩
    exact ⟨index, hl, rfl⟩
  · rintro ⟨index, hl, h⟩
    exact ⟨key.1, index, hl, h⟩

theorem keyAt_mem_activeKeys {index : Index} (hl : Landed index) (lay : Layer) :
    keyAt index lay ∈ activeKeys :=
  mem_activeKeys.2 ⟨index, hl, rfl⟩

theorem keyAt_eq_of_div_eq (lay : Layer) {index index' : Index}
    (h : index.val / 2 ^ heightBelow lay = index'.val / 2 ^ heightBelow lay) :
    keyAt index lay = keyAt index' lay := by
  simp only [keyAt, treeIndexAt, leafIndexAt, pow_add, ← Nat.div_div_eq_div_mul, h]

theorem heightBelow_le_subtreeHeight (lay : Layer) : heightBelow lay ≤ subtreeHeight :=
  le_trans (Nat.mul_le_mul_left _ (by omega)) Params.below_le

theorem card_layer_le (lay : Layer) :
    ((univ.filter Landed).image fun index => keyAt index lay).card ≤
      2 ^ (subtreeHeight - heightBelow lay) := by
  set hb := heightBelow lay
  let φ : Nat → OtsKey := fun j =>
    keyAt ⟨(j * 2 ^ hb) % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ lay
  have hfac : ∀ index : Index, keyAt index lay = φ (index.val / 2 ^ hb) := by
    intro index
    apply keyAt_eq_of_div_eq
    have hlt : index.val / 2 ^ hb * 2 ^ hb < 2 ^ totalHeight :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) index.isLt
    show index.val / 2 ^ hb = (index.val / 2 ^ hb * 2 ^ hb) % 2 ^ totalHeight / 2 ^ hb
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have himage : ((univ.filter Landed).image fun index => keyAt index lay) ⊆
      (range (2 ^ (subtreeHeight - hb))).image φ := by
    intro key hkey
    obtain ⟨index, hl, rfl⟩ := mem_image.1 hkey
    refine mem_image.2 ⟨index.val / 2 ^ hb, mem_range.2 ?_, (hfac index).symm⟩
    have hl' : index.val < 2 ^ subtreeHeight := by
      have := (mem_filter.1 hl).2
      unfold Landed at this
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      Nat.sub_add_cancel (heightBelow_le_subtreeHeight lay)]
    exact hl'
  exact (card_le_card himage).trans (card_image_le.trans (card_range _).le)

theorem card_activeKeys_le : activeKeys.card ≤ keyBound := by
  refine (card_biUnion_le).trans ?_
  refine (sum_le_sum fun lay _ => card_layer_le lay).trans (le_of_eq ?_)
  rw [keyBound, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun lay => ?_
  rfl

omit [Params] in
theorem keyBound_automated :
    @keyBound automatedUsersKey = 2 ^ 30 + 2 ^ 25 + 2 ^ 20 := by
  unfold keyBound
  decide

omit [Params] in
theorem keyBound_standard :
    @keyBound standardUsersKey = 2 ^ 20 + 2 ^ 15 + 2 ^ 10 := by
  unfold keyBound
  decide

variable [ShakeTable]

attribute [local irreducible] SignatureWitness.keyMessageValue KeyGood in
theorem canonicalMessage_eq (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (index : Index) (lay : Layer) :
    SignatureWitness.canonicalMessage f parameter seed index lay =
      SignatureWitness.keyMessageValue f parameter seed (keyAt index lay) := rfl

attribute [local irreducible] SignatureWitness.keyMessageValue KeyGood in
/-- A good table: every active key is good for what it signs. -/
theorem wotsGood_iff (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    WotsGood f parameter seed ↔ ∀ key ∈ activeKeys,
      KeyGood f parameter key.1 key.2.1 key.2.2 (SignatureWitness.keyMessageValue f parameter seed key) := by
  constructor
  · intro h key hkey
    obtain ⟨index, hl, hk⟩ := mem_activeKeys.1 hkey
    have := h index hl key.1
    rw [canonicalMessage_eq] at this
    rw [← hk]
    exact this
  · intro h index hl lay
    have := h _ (keyAt_mem_activeKeys hl lay)
    rw [canonicalMessage_eq]
    exact this

end leanSphincs.Quantum.Selection
