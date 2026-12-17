module

public import Proof.GraphView.Secrets
public import Proof.Classification.Signature

@[expose] public section

/-!
# The static WOTS+C selection cutoff: good tables

The analysis cutoff `selectionCutoff = 2^19` counters, not a change to signing: the real search keeps
`encodingAttemptLimit = 2^32` attempts. A key is good for a message (`KeyGood`) when its counter
search succeeds within the cutoff; a table is good (`WotsGood`) when every WOTS+C key on the path of
every kept instance is good for its canonical message (the FORS key or the root below). On a good
key the real search returns exactly the truncated search (`firstEncoding_cutoff`), and goodness is a
statement about the `2^19` encoding trials alone (`keyGood_iff`).
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Selection

variable [Params] [ShakeTable]

open Concrete Security

/-- The analysis cutoff on the counters of one WOTS+C search. -/
def selectionCutoff : Nat := 2 ^ 19

theorem selectionCutoff_le : selectionCutoff ≤ encodingAttemptLimit := by
  unfold selectionCutoff encodingAttemptLimit
  exact Nat.pow_le_pow_right (by decide) (by decide)

/-- The counter search of a key for a message succeeds within the cutoff. -/
def KeyGood (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) : Prop :=
  (Prefix.firstEncoding f parameter lay tree leaf message selectionCutoff 0).isSome

/-- Every key on the path of every kept instance is good for its canonical message. -/
def WotsGood (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) : Prop :=
  ∀ index : Index, Landed index → ∀ lay : Layer,
    KeyGood f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (SignatureWitness.canonicalMessage f parameter seed index lay)

section

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
  (leaf : LeafIndex) (message : HashInput)

omit [ShakeTable] in
theorem eval_encode (counter : Counter) :
    evalWithAnswerFn f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) =
      TargetSum.decodeOutput (f (Wots.encodingInput parameter lay tree leaf message counter)) := by
  simp only [encode, evalWithAnswerFn_bind, Completeness.eval_oracleHash, evalWithAnswerFn_pure,
    Wots.encodingInput]

/-- A search that succeeds within `a` attempts returns the same with any `b ≥ a` attempts. -/
theorem firstEncoding_mono : ∀ (a b start : Nat), a ≤ b →
    (Prefix.firstEncoding f parameter lay tree leaf message a start).isSome →
    Prefix.firstEncoding f parameter lay tree leaf message b start =
      Prefix.firstEncoding f parameter lay tree leaf message a start
  | 0, _, _, _, h => by simp [Prefix.firstEncoding] at h
  | a + 1, 0, _, hab, _ => absurd hab (by omega)
  | a + 1, b + 1, start, hab, h => by
      unfold Prefix.firstEncoding at h ⊢
      split
      · rfl
      · rename_i hnone
        rw [hnone] at h
        exact firstEncoding_mono a b (start + 1) (by omega) h

/-- On a good key the real search (`2^32` attempts) is the truncated search (`2^19`). -/
theorem firstEncoding_cutoff (h : KeyGood f parameter lay tree leaf message) :
    Prefix.firstEncoding f parameter lay tree leaf message encodingAttemptLimit 0 =
      Prefix.firstEncoding f parameter lay tree leaf message selectionCutoff 0 :=
  firstEncoding_mono f parameter lay tree leaf message _ _ 0 selectionCutoff_le h

theorem firstEncoding_isSome_iff : ∀ (attempts start : Nat),
    (Prefix.firstEncoding f parameter lay tree leaf message attempts start).isSome ↔
      ∃ c, start ≤ c ∧ c < start + attempts ∧ (TargetSum.decodeOutput
        (f (Wots.encodingInput parameter lay tree leaf message (BitVec.ofNat counterBits c)))).isSome
  | 0, start => by
      simp only [Prefix.firstEncoding, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨c, h1, h2, _⟩
      omega
  | attempts + 1, start => by
      unfold Prefix.firstEncoding
      rw [eval_encode]
      split
      · rename_i word hword
        simp only [Option.isSome_some, true_iff]
        exact ⟨start, le_rfl, by omega, by rw [hword]; rfl⟩
      · rename_i hnone
        rw [firstEncoding_isSome_iff attempts (start + 1)]
        constructor
        · rintro ⟨c, h1, h2, h3⟩
          exact ⟨c, by omega, by omega, h3⟩
        · rintro ⟨c, h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
          · rw [hnone] at h3
            exact absurd h3 (by simp)
          · exact ⟨c, hlt, by omega, h3⟩

/-- A good key: one of its first `2^19` encoding trials decodes. -/
theorem keyGood_iff : KeyGood f parameter lay tree leaf message ↔
    ∃ c < selectionCutoff, (TargetSum.decodeOutput
      (f (Wots.encodingInput parameter lay tree leaf message (BitVec.ofNat counterBits c)))).isSome := by
  rw [KeyGood, firstEncoding_isSome_iff]
  constructor
  · rintro ⟨c, -, h2, h3⟩
    exact ⟨c, by omega, h3⟩
  · rintro ⟨c, h2, h3⟩
    exact ⟨c, Nat.zero_le _, by omega, h3⟩

/-- A bad key: all of its first `2^19` encoding trials are rejected. -/
theorem not_keyGood_iff : ¬KeyGood f parameter lay tree leaf message ↔
    ∀ c < selectionCutoff, TargetSum.decodeOutput
      (f (Wots.encodingInput parameter lay tree leaf message (BitVec.ofNat counterBits c))) = none := by
  rw [keyGood_iff]
  simp only [not_exists, not_and, Option.not_isSome_iff_eq_none]

/-- Goodness reads the table only at the key's `2^19` trials. -/
theorem keyGood_congr {f' : QueryImpl HashSpec Id}
    (h : ∀ c < selectionCutoff, f (Wots.encodingInput parameter lay tree leaf message
      (BitVec.ofNat counterBits c)) = f' (Wots.encodingInput parameter lay tree leaf message
      (BitVec.ofNat counterBits c))) :
    KeyGood f parameter lay tree leaf message ↔ KeyGood f' parameter lay tree leaf message := by
  rw [keyGood_iff, keyGood_iff]
  exact exists_congr fun c => and_congr_right fun hc => by rw [h c hc]

end

/-- On a good table the real counter search of each kept key equals the truncated one. -/
theorem WotsGood.firstEncoding_eq {f : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {seed : MasterSeed} (h : WotsGood f parameter seed) {index : Index} (hl : Landed index)
    (lay : Layer) :
    Prefix.firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f parameter seed index lay) encodingAttemptLimit 0 =
      Prefix.firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f parameter seed index lay) selectionCutoff 0 :=
  firstEncoding_cutoff _ _ _ _ _ _ (h index hl lay)

end leanSphincs.Quantum.Selection
