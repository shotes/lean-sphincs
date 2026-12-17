module

public import Proof.Quantum.Selection.Trials
public import Proof.Quantum.Selection.Resample
public import Proof.Quantum.Selection.Numeric

@[expose] public section

/-!
# The WOTS+C selection cutoff in the QROM

A uniform table `H : D → HashOutput` on a finite domain, read by the scheme through an encoding
`embed` of its inputs, injective on short inputs (at most `Short.bound = 842` bytes). Every key signs a
message that the honest computation derives without reading a `66`-byte input
(`keyMessageValue_congr`), and its `2^19` trials are distinct `66`-byte inputs. So the trials of a key
are fresh cells chosen off the encoding cells (`prob_resample`): all of them are rejected with
probability exactly `(#rejecting / 2^256)^(2^19) ≤ (2047/2048)^(2^19)` (`prob_not_keyGood`).
A union over the active keys (`prob_not_wotsGood_le`) bounds the bad tables by
`keyBound · (2047/2048)^(2^19)`: `2^-337` automated, `2^-347` standard. No independence of the
messages is assumed: it is proved from the query structure.
-/

open Finset ENNReal OracleComp OracleSpec

namespace leanSphincs.Quantum.Selection

section Generic

variable [Params] [ShakeTable]

open Concrete Security

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The scheme's table read through `embed`. -/
def tableOf (embed : HashInput → D) (H : D → HashOutput) : QueryImpl HashSpec Id :=
  QueryImpl.ofFn fun input => H (embed input)

/-- The cells of the short `66`-byte inputs: every encoding trial. -/
noncomputable def encCells (embed : HashInput → D) : Finset D :=
  @Finset.filter D (fun z => ∃ x, Short.IsShort x ∧ x.length = encLength ∧ embed x = z)
    (Classical.decPred _) univ

/-- The cells of a key's `2^19` trials for its message under the table `H`. -/
def trialCells (embed : HashInput → D) (parameter : PublicParameter) (seed : MasterSeed)
    (key : OtsKey) (H : D → HashOutput) : Finset D :=
  (range selectionCutoff).image fun c => embed (trial parameter key.1 key.2.1 key.2.2
    (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key) c)

omit [ShakeTable] in
theorem rejecting_div_le : (#rejecting : ℝ≥0∞) / Fintype.card HashOutput ≤ 2047 / 2048 :=
  failMass_decode_le_uniform

section

variable (embed : HashInput → D)
  (hembed : ∀ x y, Short.IsShort x → Short.IsShort y → embed x = embed y → x = y)
  (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey)
include hembed

omit [DecidableEq D] in
theorem not_mem_encCells {x : HashInput} (hx : Clean x) : embed x ∉ encCells embed := by
  intro hmem
  obtain ⟨y, hy, hlen, hyx⟩ := (@Finset.mem_filter D _ (Classical.decPred _) _ _).1 hmem |>.2
  exact hx.2 (hembed x y hx.1 hy hyx.symm ▸ hlen)

theorem trialCells_subset (H : D → HashOutput) :
    trialCells embed parameter seed key H ⊆ encCells embed := by
  intro z hz
  obtain ⟨c, -, rfl⟩ := mem_image.1 hz
  have hm := keyMessageValue_length (tableOf embed H) parameter seed key
  refine (@Finset.mem_filter D _ (Classical.decPred _) _ _).2 ⟨mem_univ _, _, ?_, ?_, rfl⟩
  · exact trial_isShort parameter _ _ _ hm c
  · exact trial_length parameter _ _ _ hm c

theorem trialCells_congr (H H' : D → HashOutput) (hH : ∀ z ∉ encCells embed, H z = H' z) :
    trialCells embed parameter seed key H = trialCells embed parameter seed key H' := by
  unfold trialCells
  have h := keyMessageValue_congr parameter seed key (f := tableOf embed H) (f' := tableOf embed H')
    fun x hx => hH _ (not_mem_encCells embed hembed hx)
  rw [h]

theorem card_trialCells (H : D → HashOutput) :
    #(trialCells embed parameter seed key H) = selectionCutoff := by
  unfold trialCells
  have hm := keyMessageValue_length (tableOf embed H) parameter seed key
  rw [card_image_of_injOn, card_range]
  intro c hc c' hc' h
  exact trial_injOn_cutoff parameter _ _ _ _ (mem_range.1 hc) (mem_range.1 hc')
    (hembed _ _ (trial_isShort parameter _ _ _ hm c) (trial_isShort parameter _ _ _ hm c') h)

theorem not_keyGood_iff_trialCells (H : D → HashOutput) :
    ¬KeyGood (tableOf embed H) parameter key.1 key.2.1 key.2.2
        (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key) ↔
      ∀ z ∈ trialCells embed parameter seed key H, H z ∈ rejecting := by
  rw [not_keyGood_iff]
  simp only [trialCells, mem_image, mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, rejecting, mem_filter, mem_univ, true_and]
  rfl

variable [SampleableType (D → HashOutput)]

/-- **One key.** Its `2^19` trials are all rejected with probability exactly
`(#rejecting / 2^256)^(2^19)`. -/
theorem prob_not_keyGood :
    Pr{let H ← $ᵗ (D → HashOutput)}[¬KeyGood (tableOf embed H) parameter key.1 key.2.1 key.2.2
        (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key)] =
      ((#rejecting : ℝ≥0∞) / Fintype.card HashOutput) ^ selectionCutoff := by
  have h := prob_resample (encCells embed) (trialCells embed parameter seed key) selectionCutoff
    (trialCells_subset embed hembed parameter seed key)
    (trialCells_congr embed hembed parameter seed key)
    (card_trialCells embed hembed parameter seed key) rejecting
  simp only [not_keyGood_iff_trialCells embed hembed parameter seed key]
  exact h

/-- **The QROM selection cutoff.** For every public parameter, seed and SHAKE table, a uniform table
is bad (some active key's search fails within `2^19` counters) with probability at most
`keyBound · (2047/2048)^(2^19)`. -/
theorem prob_not_wotsGood_le :
    Pr{let H ← $ᵗ (D → HashOutput)}[¬WotsGood (tableOf embed H) parameter seed] ≤
      (keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff := by
  classical
  have hsub : (univ.filter fun H : D → HashOutput => ¬WotsGood (tableOf embed H) parameter seed) ⊆
      activeKeys.biUnion fun key => univ.filter fun H : D → HashOutput =>
        ¬KeyGood (tableOf embed H) parameter key.1 key.2.1 key.2.2
          (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key) := by
    intro H hH
    have hH' := (mem_filter.1 hH).2
    rw [wotsGood_iff] at hH'
    simp only [not_forall] at hH'
    obtain ⟨key, hkey, hbad⟩ := hH'
    exact mem_biUnion.2 ⟨key, hkey, mem_filter.2 ⟨mem_univ _, hbad⟩⟩
  have hcount := (card_le_card hsub).trans card_biUnion_le
  have hN : (Fintype.card (D → HashOutput) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc Pr{let H ← $ᵗ (D → HashOutput)}[¬WotsGood (tableOf embed H) parameter seed]
      = (#(univ.filter fun H : D → HashOutput => ¬WotsGood (tableOf embed H) parameter seed) : ℝ≥0∞) /
          Fintype.card (D → HashOutput) := SampleableType.prEvent_uniformSample _
    _ ≤ (∑ key ∈ activeKeys, (#(univ.filter fun H : D → HashOutput =>
          ¬KeyGood (tableOf embed H) parameter key.1 key.2.1 key.2.2
            (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key)) : ℝ≥0∞)) /
          Fintype.card (D → HashOutput) := by
        gcongr
        exact_mod_cast hcount
    _ = ∑ key ∈ activeKeys, Pr{let H ← $ᵗ (D → HashOutput)}[¬KeyGood (tableOf embed H) parameter
          key.1 key.2.1 key.2.2 (SignatureWitness.keyMessageValue (tableOf embed H) parameter seed key)] := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun key _ => ?_
        rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
    _ = ∑ _key ∈ activeKeys, ((#rejecting : ℝ≥0∞) / Fintype.card HashOutput) ^ selectionCutoff :=
        sum_congr rfl fun key _ => prob_not_keyGood embed hembed parameter seed key
    _ ≤ ∑ _key ∈ activeKeys, ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff :=
        sum_le_sum fun _ _ => pow_le_pow_left₀ zero_le rejecting_div_le _
    _ = (#activeKeys : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff := by
        gcongr
        exact_mod_cast card_activeKeys_le

end

end Generic

/-! ### The two keys of `Statements/Security.lean` -/

section Automated

attribute [local instance] automatedUsersKey

open Security

variable [ShakeTable] {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → HashOutput)]

/-- The automated key: a uniform table is bad with probability at most `2^-337`. -/
theorem prob_not_wotsGood_automated (embed : HashInput → D)
    (hembed : ∀ x y, Short.IsShort x → Short.IsShort y → embed x = embed y → x = y)
    (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let H ← $ᵗ (D → HashOutput)}[¬WotsGood (tableOf embed H) parameter seed] ≤
      ((2 : ℝ≥0∞) ^ 337)⁻¹ :=
  (prob_not_wotsGood_le embed hembed parameter seed).trans automated_bound

end Automated

section Standard

attribute [local instance] standardUsersKey

open Security

variable [ShakeTable] {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → HashOutput)]

/-- The standard key: a uniform table is bad with probability at most `2^-347`. -/
theorem prob_not_wotsGood_standard (embed : HashInput → D)
    (hembed : ∀ x y, Short.IsShort x → Short.IsShort y → embed x = embed y → x = y)
    (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let H ← $ᵗ (D → HashOutput)}[¬WotsGood (tableOf embed H) parameter seed] ≤
      ((2 : ℝ≥0∞) ^ 347)⁻¹ :=
  (prob_not_wotsGood_le embed hembed parameter seed).trans standard_bound

end Standard

end leanSphincs.Quantum.Selection
