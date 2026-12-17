module

public import Proof.Qrom.Assembly.JudgeTarget
public import Proof.Quantum.StaticWave.Diagonal

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment StaticWave.Cut
open scoped ENNReal Classical

variable [Params]
  (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  (root : Digest) (S : KeptDisclosures) (ex : Address → Prop) (sel : SelMem)
  (hard static : Address → Prop)

theorem no_encoding_at_cell (t : Act) (K : OtsKey) : ¬ EncCell P K (cell P ots fts sur t v) := by
  rintro ⟨msg,c,hm,hc⟩
  have hl := length_encInput P K c hm
  exact cell_ne_address (hl.le.trans (by decide)) (fun k ↦ by omega) t v hc

theorem no_digest_at_cell (t : Act) : ¬ DigestCell P root (cell P ots fts sur t v) := by
  rintro ⟨m,r,hc⟩
  have hl : (messageDigestInput P root m r).length = 120 := by
    rw [messageDigestInput_length', hashBytes_eq]
  exact cell_ne_address (hl.le.trans (by decide)) (fun k ↦ by omega) t v hc

theorem tgtH_at_cell (t : Act) :
    tgtH P ots fts sur v root S ex sel hard static (cell P ots fts sur t v) =
      labTgtH P ots fts sur v hard (cell P ots fts sur t v) := by
  refine Set.Subset.antisymm ?_ (Set.subset_union_right)
  rintro y (((hs | hc) | he) | hl)
  · rw [structTgt_cell] at hs; contradiction
  · exact (no_digest_at_cell P ots fts sur v root t hc.1).elim
  · obtain ⟨K,hK,-⟩ := he.2
    exact (no_encoding_at_cell P ots fts sur v t K hK).elim
  · exact hl

theorem tgtH_installed {t : Act} (ht : hard (cell P ots fts sur t v)) :
    tgtH P ots fts sur v root S ex sel hard static (cell P ots fts sur t v) = ∅ := by
  rw [tgtH_at_cell]
  exact Set.eq_empty_of_forall_notMem fun _ h ↦ h.1 ht

theorem tgtH_static {z : Address} {K : OtsKey} (he : EncCell P K z) (hs : static z) :
    tgtH P ots fts sur v root S ex sel hard static z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y (((hst | hc) | ht) | hl)
  · rw [structTgt_encCell P ots fts sur v he] at hst; contradiction
  · exact not_digestCell_of_encCell root he hc.1
  · exact ht.1 hs
  · obtain ⟨-,t,rfl,-⟩ := hl
    exact no_encoding_at_cell P ots fts sur v t K he

/-- The label extension replaces an empty target. It never adds a second
truncation digest to a structural or encoding target. -/
theorem card_tgtH_div_le (z : Address)
    {inst : DecidablePred (· ∈ tgtH P ots fts sur v root S ex sel hard static z)} :
    ((Finset.univ.filter fun y ↦ y ∈ tgtH P ots fts sur v root S ex sel hard static z).card : ℝ≥0∞) /
        Fintype.card DigestResponse ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S := by
  by_cases hz : ∃ t, z = cell P ots fts sur t v
  · obtain ⟨t,rfl⟩ := hz
    refine le_trans ?_ le_self_add
    rw [card_digestResponse, ← two_pow_inv_eq]
    have hs := filter_sub (fun y ↦ y ∈ tgtH P ots fts sur v root S ex sel hard static
      (cell P ots fts sur t v)) (fun y ↦ y ∈ labTgtH P ots fts sur v hard (cell P ots fts sur t v))
      fun y hy ↦ by rwa [tgtH_at_cell] at hy
    have hcard := (Finset.card_le_card hs).trans (card_labTgtH_le P ots fts sur v hard _)
    exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _
  · let e : Unit → Address → Prop := fun _ ↦ ex
    let W := hwEmpty DigestResponse Address
    let m : Finset Unit × (Unit × SelMem) := (∅,(),sel)
    refine le_trans ?_ (card_tgtE_div_le P ots fts sur v root S e W m z (inst := inferInstance))
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card (filter_sub _ _ ?_))) _
    rintro y (((hs | hc) | he) | hl)
    · exact .inl (.inl hs)
    · exact .inr hc
    · exact .inl (.inr he.2)
    · obtain ⟨-,t,ht,-⟩ := hl
      exact (hz ⟨t,ht⟩).elim

variable {M : Type}

theorem freshBound_badH (d : Multiset ForsPrice.View) (W : Hw DigestResponse Address) (m : M) (t : ℕ) :
    FreshBound (slice (BadH P ots fts sur v root (keptLeaves d) ex sel hard static) W m) t
      ((2 ^ 160 : ℝ≥0∞)⁻¹ + ForsPrice.price d) := by
  rw [price_eq_coverFraction]
  refine freshBound_slice_cellTargetBad
    (tgt := fun _ _ ↦ tgtH P ots fts sur v root (keptLeaves d) ex sel hard static) W m ?_ t
  exact fun z _ ↦ card_tgtH_div_le P ots fts sur v root (keptLeaves d) ex sel hard static z

end leanSphincs.QuantumGame.Qrom.Assembly
