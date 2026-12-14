module

public import Proof.Adaptive.Doob

@[expose] public section

/-! The Keccak-256 inputs of one signature of `m`: tweaks, encodings, the randomizer input of `m` and
the digest inputs of `m` under the key (`signClass`). Key generation queries tweaks only. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params] {α : Type}

theorem AllIn.mono {A B : Set HashInput} (hAB : A ⊆ B) {oa : OracleComp TwoHash α}
    (h : AllIn A oa) : AllIn B oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AllIn.pure _ _
  | query_bind t k ih =>
      refine (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨?_, fun u ↦ ih u (h.tail u)⟩
      rcases t with x | y
      · exact hAB h.head
      · trivial

/-- Counting the queries does not change them. -/
theorem allIn_withQueryCost {A : Set HashInput} (w : TwoHash.Domain → ℕ) {oa : OracleComp TwoHash α}
    (h : AllIn A oa) : AllIn A (withQueryCost w oa) :=
  (isQueryBound_iff_of_map_eq (fst_map_withQueryCost w oa) _ _).2 h

theorem allIn_search {β γ : Type} {A : Set HashInput} {inputs : ℕ → HashInput}
    {decode : HashOutput → Option β} {success : ℕ → β → OracleComp TwoHash γ}
    (hin : ∀ t, inputs t ∈ A) (hs : ∀ t v, AllIn A (success t v)) :
    ∀ n t, AllIn A (search inputs decode success n t)
  | 0, _ => AllIn.pure _ _
  | n + 1, t => by
      rw [search]
      refine (AllIn.oracleHash (hin t)).bind fun u ↦ ?_
      cases decode u with
      | some v => exact (isQueryBound_map_iff _ _ _ _ _).2 (hs t v)
      | none => exact allIn_search hin hs n (t + 1)

theorem allIn_sequenceDep {A : Set HashInput} : ∀ {n : ℕ} {α : Fin n → Type}
    (comp : (i : Fin n) → OracleComp TwoHash (Option (α i))), (∀ i, AllIn A (comp i)) →
      AllIn A (Concrete.sequenceDep comp)
  | 0, _, _, _ => by
      unfold Concrete.sequenceDep
      exact AllIn.pure _ _
  | n + 1, α, comp, h => by
      unfold Concrete.sequenceDep
      refine (h 0).bind fun head ↦ ?_
      rcases head with _ | head
      · exact AllIn.pure _ _
      · refine (allIn_sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) fun i ↦ h i.succ).bind
          fun tail ↦ ?_
        rcases tail with _ | tail <;> exact AllIn.pure _ _

/-- The inputs of the layers: tweaks and encodings. -/
def layerClass : Set HashInput := tweakClass ∪ ⋃ lay : Layer, encodingClass lay

theorem tweakClass_subset_layerClass : tweakClass ⊆ layerClass := Set.subset_union_left

theorem allIn_signLayer (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    AllIn layerClass (Seeded.signLayer sk index lay : OracleComp TwoHash (Option (LayerSignature lay))) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.otsSign
  dsimp only
  generalize Concrete.treeIndexAt index lay = tree
  generalize Concrete.leafIndexAt index lay = leaf
  rw [keyMessage_bind_fixLength]
  refine ((AllIn.keyMessage _ _ _ _ _).mono tweakClass_subset_layerClass).bind fun message ↦ ?_
  rw [otsSignFrom_eq_search]
  refine (allIn_search (fun t ↦ Or.inr (Set.mem_iUnion.2 ⟨lay,
      encodeInput_mem _ _ _ _ _ (fixLength_length message) t⟩))
    (fun t v ↦ (AllIn.otsOpen _ _ _ _ _ _ _).mono tweakClass_subset_layerClass) _ _).bind
    fun result ↦ ?_
  rcases result with _ | ⟨counter, values⟩
  · exact AllIn.pure _ _
  · exact ((AllIn.layerPath _ _ _ _).mono tweakClass_subset_layerClass).bind fun _ ↦ AllIn.pure _ _

/-- The inputs of one signature of `m`. -/
def signClass (sk : Seeded.SecretKey) (m : Message) : Set HashInput :=
  layerClass ∪ {randomizerHashInput sk.prf sk.parameter m} ∪
    Set.range (messageDigestInput sk.parameter sk.root m)

theorem allIn_sign (sk : Seeded.SecretKey) (m : Message) :
    AllIn (signClass sk m) (Seeded.sign sk m : OracleComp TwoHash (Option Signature)) := by
  have hL : layerClass ⊆ signClass sk m := Set.subset_union_left.trans Set.subset_union_left
  have hD : ∀ R, messageDigestInput sk.parameter sk.root m R ∈ signClass sk m :=
    fun R ↦ Or.inr ⟨R, rfl⟩
  unfold Seeded.sign Concrete.sequenceLayers
  refine (?_ : AllIn _ (leanSphincs.deriveRandomizer sk.prf sk.parameter m :
    OracleComp TwoHash Randomness)).bind fun base ↦ ?_
  · unfold leanSphincs.deriveRandomizer
    exact (AllIn.oracleHash (Or.inl (Or.inr rfl))).bind fun _ ↦ AllIn.pure _ _
  rw [signDigestLoop_eq_search]
  refine (allIn_search (fun t ↦ hD _) (fun _ _ ↦ AllIn.pure _ _) _ _).bind fun found ↦ ?_
  rcases found with _ | ⟨randomness, idx⟩
  · exact AllIn.pure _ _
  refine (?_ : AllIn _ (Concrete.messageDigest sk.parameter sk.root m randomness :
    OracleComp TwoHash MessageDigest)).bind fun digest ↦ ?_
  · unfold Concrete.messageDigest
    refine (AllIn.sequenceFin _ fun call ↦ ?_).bind fun _ ↦ AllIn.pure _ _
    unfold Concrete.messageDigestCall
    exact AllIn.oracleHash (hD _)
  refine ((AllIn.forsOpen _ _ _ _).mono (tweakClass_subset_layerClass.trans hL)).bind
    fun opening ↦ ?_
  refine (allIn_sequenceDep _ fun lay ↦ (allIn_signLayer sk _ lay).mono hL).bind
    fun layers ↦ ?_
  rcases layers with _ | layers <;> exact AllIn.pure _ _

/-! ### Lengths -/

theorem randomizerHashInput_length' (prf : HashOutput) (P : PublicParameter) (m : Message) :
    (randomizerHashInput prf P m).length = 112 :=
  length_of_mem_randomizerClass ⟨prf, P, m, rfl⟩

theorem messageDigestInput_length (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) : (messageDigestInput P root m R).length = 120 :=
  length_of_mem_digestClass ⟨P, root, m, R, rfl⟩

theorem randomizerHashInput_ne_messageDigestInput (prf : HashOutput) (P P' : PublicParameter)
    (root : Digest) (m m' : Message) (R : Randomness) :
    randomizerHashInput prf P m ≠ messageDigestInput P' root m' R := fun h ↦ by
  have := congrArg List.length h
  rw [randomizerHashInput_length', messageDigestInput_length] at this
  omega

theorem randomizerHashInput_not_mem_tweakClass (prf : HashOutput) (P : PublicParameter)
    (m : Message) : randomizerHashInput prf P m ∉ tweakClass := by
  rintro ⟨P', d, p, k, -, hp, h⟩
  have := congrArg List.length h
  rw [randomizerHashInput_length', Security.tweakableHashInput_length', hp, hashBytes_eq] at this
  omega

theorem randomizerHashInput_not_mem_layerClass (prf : HashOutput) (P : PublicParameter)
    (m : Message) : randomizerHashInput prf P m ∉ layerClass := by
  rintro (ht | he)
  · exact randomizerHashInput_not_mem_tweakClass prf P m ht
  · obtain ⟨lay, he⟩ := Set.mem_iUnion.1 he
    have := length_of_mem_encodingClass he
    rw [randomizerHashInput_length'] at this
    omega

theorem messageDigestInput_not_mem_layerClass (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) : messageDigestInput P root m R ∉ layerClass := by
  rintro (ht | he)
  · exact not_mem_digestClass_of_mem_tweakClass ht ⟨P, root, m, R, rfl⟩
  · obtain ⟨lay, he⟩ := Set.mem_iUnion.1 he
    have := length_of_mem_encodingClass he
    rw [messageDigestInput_length] at this
    omega

/-- The randomizer input of `m'` is an input of a signature of `m` only for `m' = m`. -/
theorem eq_of_randomizerHashInput_mem_signClass {sk : Seeded.SecretKey} {m m' : Message}
    (h : randomizerHashInput sk.prf sk.parameter m' ∈ signClass sk m) : m' = m := by
  rcases h with (hl | hr) | ⟨R, hR⟩
  · exact absurd hl (randomizerHashInput_not_mem_layerClass _ _ _)
  · exact (Security.randomizerHashInput_injective hr).2.2
  · exact absurd hR.symm (randomizerHashInput_ne_messageDigestInput _ _ _ _ _ _ _)

/-- A digest input of `m'` is an input of a signature of `m` only for `m' = m`. -/
theorem eq_of_messageDigestInput_mem_signClass {sk : Seeded.SecretKey} {m m' : Message}
    {R : Randomness} (h : messageDigestInput sk.parameter sk.root m' R ∈ signClass sk m) :
    m' = m := by
  rcases h with (hl | hr) | ⟨R', hR⟩
  · exact absurd hl (messageDigestInput_not_mem_layerClass _ _ _ _)
  · exact absurd hr (randomizerHashInput_ne_messageDigestInput _ _ _ _ _ _ _).symm
  · exact (Security.messageDigestInput_injective hR).2.2.1.symm

/-- A run on inputs in `A` caches no new Keccak-256 input outside `A`. -/
theorem cached_of_allIn {A : Set HashInput} {oa : OracleComp TwoHash α} (hin : AllIn A oa)
    (c : Cache) (o : α × Cache) (ho : o ∈ support (roRun oa c)) (x : HashInput)
    (hx : o.2 (Sum.inl x) ≠ none) : x ∈ A ∨ c (Sum.inl x) ≠ none :=
  keysIn_of_allIn (C := A ∪ {x | c (Sum.inl x) ≠ none}) hin Set.subset_union_left c
    (fun _ hx ↦ Or.inr hx) o ho x hx

end leanSphincs.Signing

end
