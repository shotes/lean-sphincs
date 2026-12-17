module

public import Proof.Qrom.Assembly.EventWinTable
public import Proof.Qrom.Assembly.MassSecret
public import Proof.Spec.BridgeKeygen

@[expose] public section

/-!
# The hidden end-read branches of a win: one addressed read, one undisclosed source

The two hidden branches of `win_classes_agree` — a hidden chain predecessor at a landed key, and a
fresh canonical opening querying an unrevealed FORS secret — each contain, in the verifier's trace,
an **addressed read**: an input whose address is the structural cell of a specific retained
position, which the digest oracle answers with the table value (`hiddenChain_read`,
`hiddenSecret_read`). The position depends on one specific undisclosed coordinate:

* **Disclosure semantics.** A signature through a key reveals, on chain `i`, the chain value at
  the step of its selected word `w i`; the selected word of a landed key is fixed by the index
  (`chosenWord`), so every disclosure on that key's chains lies at or above `w i`
  (`WordDisclosed`, built from `keyReveal`). A FORS leaf is disclosed when the transcript's
  disclosures contain it (`LeavesDisclosed`).
* **The chain read** (`chain_below_source`): the read step `j < w i` is a chain start (`j = 0`,
  sealed, carrying the secret chain start in its slot) or has the unique predecessor `j - 1`, which
  is not known from any disclosure set obeying the word (`not_known_chain_below`), hence a secret
  dependency (`secretDep_chain_below`) — exactly the inputs counted by the structural mass
  `Mass.sum_queryWeight_secret_graph_le`.
* **The FORS read** (`fleaf_source`): the leaf cell is sealed, carries the leaf secret and is not
  known.
* **The secret slices** (`keyedRead_mem`): a chain start or FORS leaf secret of the private game is
  20 bytes of one slot of the private table `T` at a fixed offset (`secret_slice`, `keyedRead`), so
  the cell fixes that stream into `Mass.sliceSet` (`keyedRead_mem_slice`), a `2^-160` fraction
  (`keyedRead_frac_le`): the `hF`, `hκ` of a one-source assignment (`Mass.oneSources`) at a sealed
  position.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph Stopped PrunedGraph
open scoped ENNReal

/-! ## Disclosure semantics on the structural graph -/

section graph

variable [Params] {P : PublicParameter} {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest}
  {fts : ForsSecrets} {sur : Fin maxLayerHeight → Digest}

/-- Every revealed chain position of the key `(l, t, a)` lies at or above the step that the
selected word `w` discloses: position `j` of chain `i` holds the value at step `j + 1`. -/
def WordDisclosed (R : Set Act) (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) : Prop :=
  ∀ s ∈ R, ∀ (i : ChainIndex) (j : ChainStep), s.1 = .chain l t a i j → (w i).val ≤ j.val + 1

/-- The chain positions a signature through the key `(l, t, a)` with the word `w` discloses: on
chain `i`, the position holding the value at step `w i`. -/
def keyReveal (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) : Set Act :=
  {s | ∃ (i : ChainIndex) (j : ChainStep), s.1 = .chain l t a i j ∧ j.val + 1 = (w i).val}

/-- Every FORS leaf position that is revealed is disclosed by `rev`. -/
def LeavesDisclosed (R : Set Act) (rev : Disclosures) : Prop :=
  ∀ s ∈ R, ∀ (idx : Index) (κ : FTree) (lf : FLeaf), s.1 = .fleaf idx κ lf → lf ∈ rev idx κ

theorem wordDisclosed_keyReveal (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) :
    WordDisclosed (keyReveal l t a w) l t a w := by
  rintro s ⟨i', j', hs, hj⟩ i j he
  rw [hs] at he
  cases he
  omega

/-- The disclosures of another key say nothing about the chains of `(l, t, a)`. -/
theorem wordDisclosed_keyReveal_ne {l l' : Layer} {t t' : TreeIndex} {a a' : LeafIndex}
    (w w' : Encoding) (hne : (l', t', a') ≠ (l, t, a)) :
    WordDisclosed (keyReveal l' t' a' w') l t a w := by
  rintro s ⟨i', j', hs, -⟩ i j he
  rw [hs] at he
  cases he
  exact absurd rfl hne

theorem WordDisclosed.union {R R' : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (h : WordDisclosed R l t a w) (h' : WordDisclosed R' l t a w) :
    WordDisclosed (R ∪ R') l t a w := by
  rintro s (hs | hs)
  · exact h s hs
  · exact h' s hs

/-- **A known chain position lies at or above the word.** Known positions are revealed or rebuilt
from known dependencies; a chain start is sealed, a later step depends on its predecessor alone. -/
theorem known_chain_ge {R : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex} {w : Encoding}
    (hR : WordDisclosed R l t a w) {s : Act} (hs : (Graph.table P ots fts sur).Known R s) :
    ∀ (i : ChainIndex) (j : ChainStep), s.1 = .chain l t a i j → (w i).val ≤ j.val + 1 := by
  refine RankedTable.Known.subset (K := {s : Act | ∀ (i : ChainIndex) (j : ChainStep),
    s.1 = .chain l t a i j → (w i).val ≤ j.val + 1}) (fun s hs ↦ hR s hs) ?_ hs
  rintro ⟨s, hsa⟩ hns hdeps i j he
  change s = _ at he
  subst he
  by_cases hj : j.val = 0
  · exact absurd (Or.inl hj) hns
  · have hj0 : 0 < j.val := Nat.pos_of_ne_zero hj
    have hp := hdeps (Graph.prev hj0 hsa)
      (by rw [Graph.deps_chain P ots fts sur hj0 hsa]; exact Finset.mem_singleton_self _)
    have h := hp i ⟨j.val - 1, by omega⟩ rfl
    change (w i).val ≤ j.val - 1 + 1 at h
    omega

/-- A chain position strictly below the disclosed step is not known. -/
theorem not_known_chain_below {R : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (hR : WordDisclosed R l t a w) {s : Act} {i : ChainIndex} {j : ChainStep}
    (hs : s.1 = .chain l t a i j) (hj : j.val + 1 < (w i).val) :
    ¬ (Graph.table P ots fts sur).Known R s := fun hk ↦
  absurd (known_chain_ge hR hk i j hs) (by omega)

/-- **The source of a read below the word.** A chain read at a step `j < w i` is a chain start —
sealed, carrying the secret chain start — or has the unique predecessor `j - 1`, undisclosed and not
known. -/
theorem chain_below_source {R : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (hR : WordDisclosed R l t a w) {i : ChainIndex} {j : ChainStep}
    (h : active (.chain l t a i j)) (hj : j.val < (w i).val) (v : Act → DigestResponse) :
    (j.val = 0 ∧ (Graph.table P ots fts sur).sealed ⟨_, h⟩ ∧
      slotBytes ((Graph.table P ots fts sur).cell ⟨_, h⟩ v) 0 = bytesLE hashBytes (ots l t a i)) ∨
    ∃ hj0 : 0 < j.val, (Graph.table P ots fts sur).deps ⟨_, h⟩ = {Graph.prev hj0 h} ∧
      Graph.prev hj0 h ∉ R ∧ ¬ (Graph.table P ots fts sur).Known R (Graph.prev hj0 h) := by
  by_cases hz : j.val = 0
  · exact Or.inl ⟨hz, Or.inl hz, slotBytes_chain_zero P ots fts sur hz h v⟩
  · have hj0 : 0 < j.val := Nat.pos_of_ne_zero hz
    have hk : ¬ (Graph.table P ots fts sur).Known R (Graph.prev hj0 h) :=
      not_known_chain_below hR (i := i) (j := ⟨j.val - 1, by omega⟩) rfl
        (by change j.val - 1 + 1 < _; omega)
    exact Or.inr ⟨hj0, Graph.deps_chain P ots fts sur hj0 h,
      (RankedTable.not_known_iff.mp hk).1, hk⟩

/-- A positive read below the word has a secret dependency: it is counted by the structural mass. -/
theorem secretDep_chain_below {R : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (hR : WordDisclosed R l t a w) {i : ChainIndex} {j : ChainStep}
    (h : active (.chain l t a i j)) (hj : j.val < (w i).val) (hj0 : 0 < j.val) :
    (Graph.table P ots fts sur).SecretDep R ⟨_, h⟩ :=
  ⟨Graph.prev hj0 h, by rw [Graph.deps_chain P ots fts sur hj0 h]; exact Finset.mem_singleton_self _,
    not_known_chain_below hR (i := i) (j := ⟨j.val - 1, by omega⟩) rfl
      (by change j.val - 1 + 1 < _; omega)⟩

/-- Every read below the word is a hidden cell. -/
theorem hiddenCell_chain_below {R : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (hR : WordDisclosed R l t a w) {i : ChainIndex} {j : ChainStep}
    (h : active (.chain l t a i j)) (hj : j.val < (w i).val) :
    (Graph.table P ots fts sur).HiddenCell R ⟨_, h⟩ := by
  refine RankedTable.hiddenCell_iff.mpr ?_
  by_cases hz : j.val = 0
  · exact Or.inl (Or.inl hz)
  · exact Or.inr (secretDep_chain_below hR h hj (Nat.pos_of_ne_zero hz))

/-- **The source of an undisclosed FORS leaf read**: the cell is sealed, carries the leaf secret,
and the leaf is neither revealed nor known. -/
theorem fleaf_source {R : Set Act} {rev : Disclosures} (hR : LeavesDisclosed R rev) (idx : Index)
    (κ : FTree) (lf : FLeaf) (hlf : lf ∉ rev idx κ) (v : Act → DigestResponse) :
    (Graph.table P ots fts sur).sealed ⟨.fleaf idx κ lf, trivial⟩ ∧
    slotBytes ((Graph.table P ots fts sur).cell ⟨.fleaf idx κ lf, trivial⟩ v) 0 =
      bytesLE hashBytes (fts idx κ lf) ∧
    (⟨.fleaf idx κ lf, trivial⟩ : Act) ∉ R ∧
    ¬ (Graph.table P ots fts sur).Known R ⟨.fleaf idx κ lf, trivial⟩ := by
  have hsealed : (Graph.table P ots fts sur).sealed ⟨.fleaf idx κ lf, trivial⟩ := Or.inl trivial
  have hnr : (⟨.fleaf idx κ lf, trivial⟩ : Act) ∉ R := fun hm ↦ hlf (hR _ hm idx κ lf rfl)
  refine ⟨hsealed, slotBytes_fleaf P ots fts sur trivial v, hnr, fun hk ↦ ?_⟩
  rcases RankedTable.known_iff.mp hk with hm | hreb
  · exact hnr hm
  · exact hreb.1 hsealed

end graph

/-! ## The reads in the verifier's trace -/

section trace

variable [Params] [ShakeTable]

/-- **A hidden predecessor is the input of a retained chain position below the word.** -/
theorem hiddenPredecessor_hit (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
    (hcons : Consistent f P seed (labels sur v)) {l : Layer} {t : TreeIndex} {a : LeafIndex}
    (hact : KeyActive l t a) {w : Encoding} {tr : List HashInput}
    (h : Wots.HiddenPredecessor f P l t a w (Completeness.otsSecret f P l t a seed) tr) :
    ∃ (i : ChainIndex) (j : ChainStep), j.val < (w i).val ∧
      Graph.input P (otsSecrets f P seed) (ftsSecrets f P seed) sur ⟨.chain l t a i j, hact⟩ v ∈ tr := by
  obtain ⟨i, j, hj, hmem⟩ := h
  refine ⟨i, j, hj, ?_⟩
  change canonicalGraphInput P (otsSecrets f P seed) (ftsSecrets f P seed) (.chain l t a i j)
    (labels sur v) ∈ tr
  rw [chain_input f P seed (labels sur v) hcons l t a hact i j]
  exact hmem

/-- **An unrevealed FORS secret query is the input of an undisclosed FORS leaf position.** -/
theorem hiddenSecretQuery_hit (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) {rev : Disclosures}
    {tr : List HashInput} (h : Fors.HiddenSecretQuery f P seed rev tr) :
    ∃ (idx : Index) (κ : FTree) (lf : FLeaf), lf ∉ rev idx κ ∧
      Graph.input P (otsSecrets f P seed) (ftsSecrets f P seed) sur ⟨.fleaf idx κ lf, trivial⟩ v ∈
        tr := by
  obtain ⟨idx, κ, lf, hlf, hmem⟩ := h
  refine ⟨idx, κ, lf, hlf, ?_⟩
  change canonicalGraphInput P (otsSecrets f P seed) (ftsSecrets f P seed) (.fleaf idx κ lf)
    (labels sur v) ∈ tr
  rw [fleaf_input f P seed (labels sur v) idx κ lf]
  exact hmem

end trace

/-! ## The secret slices of the private table -/

section slice

theorem extractLsb'_cast {w u : ℕ} (h : w = u) (x : BitVec w) (s l : ℕ) :
    (x.cast h).extractLsb' s l = x.extractLsb' s l := by
  subst h
  rfl

variable [Params]

theorem bytesLE_cast {m n : ℕ} (hmn : m = n) (h : 8 * m = 8 * n) (y : BitVec (8 * m)) :
    bytesLE n (y.cast h) = bytesLE m y := by
  subst hmn
  rfl

/-- The 22 address bytes a SHAKE256 derivation input carries after the public parameter. -/
theorem keygen_window (par : PublicParameter) (d : KeygenDomain) (seed : MasterSeed) :
    ((keygenHashInput par d seed).drop 20).take 22 = fieldBytes (keygenDomainFields d) := by
  unfold keygenHashInput
  rw [List.append_assoc, List.drop_left' ((bytesLE_length hashBytes par).trans hashBytes_eq),
    List.take_left' (fieldBytes_length _)]

/-- Equal address bytes have equal types. -/
theorem fieldBytes_type {F G : TweakFields} (h : fieldBytes F = fieldBytes G) : F.type = G.type := by
  unfold fieldBytes at h
  obtain ⟨h1, -⟩ := List.append_inj h (by simp [bytesBE_length])
  obtain ⟨h2, -⟩ := List.append_inj h1 (by simp [bytesBE_length])
  obtain ⟨h3, -⟩ := List.append_inj h2 (by simp [bytesBE_length])
  obtain ⟨-, h4⟩ := List.append_inj h3 (by simp [bytesBE_length])
  have e := congrArg (fun l ↦ ofBytesLE 1 l.reverse) h4
  simpa only [bytesBE, List.reverse_reverse, ofBytesLE_bytesLE] using e

/-- A derivation domain whose type is not `KEYS` does not address the key pair's slot. -/
theorem fieldBytes_ne_keys {d : KeygenDomain}
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) :
    fieldBytes (keygenDomainFields d) ≠ adrs 0 0 KEYS := by
  rw [adrs_keys]
  exact fun e ↦ hd (fieldBytes_type e)

/-- The private slot read by a derivation domain other than the key pair's. -/
def domainSlot (d : KeygenDomain)
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) : Private.Slot :=
  ⟨Private.vec (fieldBytes (keygenDomainFields d)) (fieldBytes_length _), by
    rw [Private.vec_toList]; exact fieldBytes_ne_keys hd⟩

theorem ots_type_ne (l : Layer) (t : TreeIndex) (a : LeafIndex) :
    (keygenDomainFields (.ots l t a)).type ≠ (keygenDomainFields .keys).type := by
  simp only [keygenDomainFields, treeFields, globalFields]
  decide

theorem fors_type_ne (idx : Index) (κ : FTree) :
    (keygenDomainFields (.fors idx κ)).type ≠ (keygenDomainFields .keys).type := by
  simp only [keygenDomainFields, instanceFields, treeFields, globalFields]
  decide

/-- The private slot of the chain starts of the key `(l, t, a)`. -/
def otsSlot (l : Layer) (t : TreeIndex) (a : LeafIndex) : Private.Slot :=
  domainSlot (.ots l t a) (ots_type_ne l t a)

/-- The private slot of the leaf secrets of FORS tree `κ` of instance `idx`. -/
def forsSlot (idx : Index) (κ : FTree) : Private.Slot :=
  domainSlot (.fors idx κ) (fors_type_ne idx κ)

/-- The private expansion of a derivation input is its slot of the private table. -/
theorem expansion_domain (P : Private.Word) (T : Private.Table) (par : PublicParameter)
    (d : KeygenDomain) (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type)
    (seed : MasterSeed) :
    Private.expansion P Private.zeros T (keygenHashInput par d seed) 20480 =
      (T (domainSlot d hd)).toList := by
  rw [Private.expansion, keygen_window, Private.readSlot, dite_eq_left (fieldBytes_length _),
    dite_eq_left (fieldBytes_ne_keys hd), Private.resize_eq (by simp)]
  exact List.take_of_length_le (by simp)

theorem slice_bound_chain (i : ChainIndex) : 20 * i.val + 20 ≤ 20480 := by
  have := i.isLt
  have h := numChains_eq
  omega

theorem slice_bound_fleaf (hsb : shakeBytes = 20480) (lf : FLeaf) : 20 * lf.val + 20 ≤ 20480 := by
  have hle : hashBytes * 2 ^ forsHeight ≤ shakeBytes := Nat.mul_le_mul_left _ (le_max_right _ _)
  rw [hashBytes_eq, hsb] at hle
  have := lf.isLt
  omega

/-- The private stream a sealed (keyed) position reads, with the offset of its secret. -/
def keyedRead : Position → Option (Private.Slot × ℕ)
  | .chain l t a i j => if j.val = 0 then some (otsSlot l t a, 20 * i.val) else none
  | .fleaf idx κ lf => some (forsSlot idx κ, 20 * lf.val)
  | _ => none

theorem keyedRead_bound (hsb : shakeBytes = 20480) (s : Position) {sl : Private.Slot} {o : ℕ}
    (hs : keyedRead s = some (sl, o)) : o + 20 ≤ 20480 := by
  cases s with
  | chain l t a i j =>
      simp only [keyedRead] at hs
      split at hs
      · cases hs; exact slice_bound_chain i
      · cases hs
  | fleaf idx κ lf =>
      simp only [keyedRead] at hs
      cases hs
      exact slice_bound_fleaf hsb lf
  | leaf => simp [keyedRead] at hs
  | node => simp [keyedRead] at hs
  | fnode => simp [keyedRead] at hs
  | froots => simp [keyedRead] at hs

/-- **A keyed cell costs `2^-160`**: the streams its cell admits are a `2^-160` fraction. -/
theorem keyedRead_frac_le (hsb : shakeBytes = 20480) (s : Position) {sl : Private.Slot} {o : ℕ}
    (hs : keyedRead s = some (sl, o)) (w : List UInt8) :
    ((Mass.sliceSet 20480 o w).card : ℝ≥0∞) * (Fintype.card Private.Stream : ℝ≥0∞)⁻¹ ≤
      Mass.hiddenRate :=
  Mass.frac_streamSlice_le (keyedRead_bound hsb s hs) w

variable [ShakeTable] (P : Private.Word) (T : Private.Table)

/-- The bytes of a part of a SHAKE256 answer that reads the private expansion. -/
theorem bytes_secretOf (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (x : HashInput) (k : ℕ) (hk : 20 * k + 20 ≤ 20480) :
    bytesLE hashBytes (secretOf k (ShakeTable.fn x)) =
      ((Private.expansion P Private.zeros T x 20480).drop (20 * k)).take 20 := by
  have h20 := hashBytes_eq
  have hs := bytesLE_slice (n := shakeBytes) (k := hashBytes) (s := hashBytes * k)
    (ShakeTable.fn x) (digestBits * k) (by rw [digestBits, Nat.mul_assoc]) (by rw [h20, hsb]; omega)
  rw [hsh] at hs
  rw [show (20 : ℕ) = hashBytes from h20.symm, hs]
  rfl

/-- **A secret of the private game is a slice of one slot of the private table.** -/
theorem secret_slice (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (par : PublicParameter) (d : KeygenDomain)
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) (seed : MasterSeed)
    (k : ℕ) (hk : 20 * k + 20 ≤ 20480) :
    bytesLE hashBytes (secretOf k (ShakeTable.fn (keygenHashInput par d seed))) =
      ((T (domainSlot d hd)).toList.drop (20 * k)).take 20 := by
  rw [bytes_secretOf P T hsb hsh _ k hk, expansion_domain]

/-- **The cell of a keyed position fixes the slot it reads on 20 bytes.** At any structural table
of the key material of the private expansion (any parameter, seed, surrogates and Keccak), the chain
start or FORS leaf cell carries the 20 bytes of its private slot at its offset. -/
theorem keyedRead_mem (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (s : Act) {sl : Private.Slot}
    {o : ℕ} (hs : keyedRead s.1 = some (sl, o)) :
    ((T sl).toList.drop o).take 20 =
      slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell s v) 0 := by
  obtain ⟨pos, hpos⟩ := s
  cases pos with
  | chain l t a i j =>
      simp only [keyedRead] at hs
      split at hs
      · rename_i hz
        cases hs
        rw [slotBytes_chain_zero _ _ _ _ hz hpos v]
        change _ = bytesLE hashBytes (Completeness.otsSecret f par l t a seed i)
        rw [Completeness.otsSecret_eq]
        exact (secret_slice P T hsb hsh par (.ots l t a) (ots_type_ne l t a) seed i.val
          (slice_bound_chain i)).symm
      · cases hs
  | fleaf idx κ lf =>
      simp only [keyedRead] at hs
      cases hs
      rw [slotBytes_fleaf _ _ _ _ hpos v]
      change _ = bytesLE hashBytes (Completeness.forsSecretValue f par idx κ seed lf)
      rw [Completeness.forsSecretValue_eq]
      exact (secret_slice P T hsb hsh par (.fors idx κ) (fors_type_ne idx κ) seed lf.val
        (slice_bound_fleaf hsb lf)).symm
  | leaf => simp [keyedRead] at hs
  | node => simp [keyedRead] at hs
  | fnode => simp [keyedRead] at hs
  | froots => simp [keyedRead] at hs



/-- **The one-source fact at a keyed cell**: the cell fixes the private stream it reads into
`Mass.sliceSet` (the `hF` of `Mass.oneSources`, at the rate `keyedRead_frac_le`). -/
theorem keyedRead_mem_slice (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (s : Act) {sl : Private.Slot}
    {o : ℕ} (hs : keyedRead s.1 = some (sl, o)) :
    T sl ∈ Mass.sliceSet 20480 o
      (slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell s v) 0) := by
  rw [Mass.mem_sliceSet]
  exact @keyedRead_mem _ _ P T hsb hsh f par seed sur v s _ _ hs

/-! ## The hidden branches of a win, at any key material of the private expansion -/

/-- **A hidden predecessor is an addressed read with one undisclosed source.** At a landed key whose
labels are consistent with `f`, and a digest oracle `H` agreeing with the table, a hidden predecessor
for the word `w` gives a trace input whose address is the cell of the chain position `j < w i`,
answered with the table value; for every disclosure set obeying `w` the position is a chain start
whose cell fixes its private slot on 20 bytes, or its unique predecessor is undisclosed and not
known. -/
theorem hiddenChain_read_gen (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (H : Address → DigestResponse)
    (hagree : ∀ s : Act,
      H (Graph.cell par (otsSecrets f par seed) (ftsSecrets f par seed) sur s v) = v s)
    (hcons : Consistent f par seed (labels sur v)) (idx : Index) (hland : Landed idx) (lay : Layer)
    (w : Encoding) (tr : List HashInput)
    (hhp : Wots.HiddenPredecessor f par lay (keyTree idx lay) (keyLeaf idx lay) w
      (Completeness.otsSecret f par lay (keyTree idx lay) (keyLeaf idx lay) seed) tr) :
    ∃ (i : ChainIndex) (j : ChainStep) (h : active (.chain lay (keyTree idx lay) (keyLeaf idx lay) i j)),
      j.val < (w i).val ∧
      (∃ x ∈ tr, address x =
          (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell ⟨_, h⟩ v ∧
        H (address x) = v ⟨_, h⟩) ∧
      ∀ Rv : Set Act, WordDisclosed Rv lay (keyTree idx lay) (keyLeaf idx lay) w →
        (j.val = 0 ∧ (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).sealed
            ⟨_, h⟩ ∧
          keyedRead (.chain lay (keyTree idx lay) (keyLeaf idx lay) i j) =
            some (otsSlot lay (keyTree idx lay) (keyLeaf idx lay), 20 * i.val) ∧
          ((T (otsSlot lay (keyTree idx lay) (keyLeaf idx lay))).toList.drop (20 * i.val)).take 20 =
            (slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell
              ⟨_, h⟩ v) 0)) ∨
        ∃ hj0 : 0 < j.val,
          (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).deps ⟨_, h⟩ =
            {Graph.prev hj0 h} ∧
          Graph.prev hj0 h ∉ Rv ∧
          ¬ (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).Known Rv
            (Graph.prev hj0 h) := by
  have hact : KeyActive lay (keyTree idx lay) (keyLeaf idx lay) := ⟨idx, hland, rfl, rfl⟩
  obtain ⟨i, j, hj, hmem⟩ := hiddenPredecessor_hit f par seed sur v hcons hact hhp
  refine ⟨i, j, hact, hj, ⟨_, hmem, rfl, hagree _⟩, fun Rv hRv ↦ ?_⟩
  rcases chain_below_source (P := par) (ots := otsSecrets f par seed) (fts := ftsSecrets f par seed)
    (sur := sur) hRv hact hj v with ⟨hz, hsealed, -⟩ | hsrc
  · have hk : keyedRead (.chain lay (keyTree idx lay) (keyLeaf idx lay) i j) =
        some (otsSlot lay (keyTree idx lay) (keyLeaf idx lay), 20 * i.val) := by
      simp only [keyedRead, hz, ↓reduceIte]
    exact Or.inl ⟨hz, hsealed, hk, @keyedRead_mem _ _ P T hsb hsh f par seed sur v
      ⟨.chain lay (keyTree idx lay) (keyLeaf idx lay) i j, hact⟩ _ _ hk⟩
  · exact Or.inr hsrc

/-- **An unrevealed FORS secret query is an addressed read of a sealed undisclosed leaf.** With a
digest oracle `H` agreeing with the table, a query of an honest FORS secret outside the disclosures
`rev` gives a trace input whose address is the cell of that leaf, answered with the table value; the
cell fixes the leaf's private slot on 20 bytes, and the leaf is not known from any disclosure set
obeying `rev`. -/
theorem hiddenSecret_read_gen (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (H : Address → DigestResponse)
    (hagree : ∀ s : Act,
      H (Graph.cell par (otsSecrets f par seed) (ftsSecrets f par seed) sur s v) = v s)
    (rev : Disclosures) (tr : List HashInput) (hq : Fors.HiddenSecretQuery f par seed rev tr) :
    ∃ (idx : Index) (κ : FTree) (lf : FLeaf), lf ∉ rev idx κ ∧
      (∃ x ∈ tr, address x = (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed)
          sur).cell ⟨.fleaf idx κ lf, trivial⟩ v ∧
        H (address x) = v ⟨.fleaf idx κ lf, trivial⟩) ∧
      keyedRead (.fleaf idx κ lf) = some (forsSlot idx κ, 20 * lf.val) ∧
      ((T (forsSlot idx κ)).toList.drop (20 * lf.val)).take 20 =
        (slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell
          ⟨.fleaf idx κ lf, trivial⟩ v) 0) ∧
      ∀ Rv : Set Act, LeavesDisclosed Rv rev →
        (⟨.fleaf idx κ lf, trivial⟩ : Act) ∉ Rv ∧
        ¬ (Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).Known Rv
          ⟨.fleaf idx κ lf, trivial⟩ := by
  obtain ⟨idx, κ, lf, hlf, hmem⟩ := hiddenSecretQuery_hit f par seed sur v hq
  have hk : keyedRead (.fleaf idx κ lf) = some (forsSlot idx κ, 20 * lf.val) := rfl
  refine ⟨idx, κ, lf, hlf, ⟨_, hmem, rfl, hagree _⟩, hk,
    @keyedRead_mem _ _ P T hsb hsh f par seed sur v ⟨.fleaf idx κ lf, trivial⟩ _ _ hk,
    fun Rv hRv ↦ ?_⟩
  obtain ⟨-, -, hnr, hnk⟩ := fleaf_source (P := par) (ots := otsSecrets f par seed)
    (fts := ftsSecrets f par seed) (sur := sur) hRv idx κ lf hlf v
  exact ⟨hnr, hnk⟩

end slice

section profile

variable (p : Profile)

/-- The private game's SHAKE256 is the private expansion, `20480` bytes. -/
theorem shakeFn_bytes (P : Private.Word) (T : Private.Table) :
    letI := p.params
    shakeBytes = 20480 ∧
      ∀ x, bytesLE shakeBytes (shakeFn p P T x) = Private.expansion P Private.zeros T x 20480 := by
  let := p.params
  have hsb : shakeBytes = 20480 := by
    have := shakeOutputBits_eq p
    unfold shakeOutputBits at this
    omega
  refine ⟨hsb, fun x ↦ ?_⟩
  calc bytesLE shakeBytes (shakeFn p P T x)
      = bytesLE 20480 (ofBytesLE 20480 (Private.expansion P Private.zeros T x 20480)) :=
        bytesLE_cast hsb.symm (shakeOutputBits_eq p).symm _
    _ = Private.expansion P Private.zeros T x 20480 :=
        bytesLE_ofBytesLE (bytes := Private.expansion P Private.zeros T x 20480)
          (Private.length_resize _ _)


/-! ## The hidden branches of `win_classes_agree` -/

/-- **The hidden-chain branch of `win_classes_agree` is an addressed read with one undisclosed
source**, at the fixed selected word `chosenWord` of the landed key (`hiddenChain_read_gen`). -/
theorem hiddenChain_read (H : Digests) (P : Private.Word) (T : Private.Table) (R : Private.Bases)
    (o : Output) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let f := keccakFn H R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let sur := surrogates pk.parameter seed
    let idx := index f pk m σ
    (∀ s : Act, H (Graph.cell pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) sur s v) = v s) →
    (Landed idx ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree idx lay) (keyLeaf idx lay)
        (chosenWord f pk.parameter seed idx lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree idx lay) (keyLeaf idx lay) seed)
        (trace f pk m σ)) →
    ∃ (lay : Layer) (i : ChainIndex) (j : ChainStep)
      (h : active (.chain lay (keyTree idx lay) (keyLeaf idx lay) i j)),
      j.val < (chosenWord f pk.parameter seed idx lay i).val ∧
      (∃ x ∈ trace f pk m σ, address x = (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
          (ftsSecrets f pk.parameter seed) sur).cell ⟨_, h⟩ v ∧
        H (address x) = v ⟨_, h⟩) ∧
      ∀ Rv : Set Act, WordDisclosed Rv lay (keyTree idx lay) (keyLeaf idx lay)
          (chosenWord f pk.parameter seed idx lay) →
        (j.val = 0 ∧ (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
            (ftsSecrets f pk.parameter seed) sur).sealed ⟨_, h⟩ ∧
          keyedRead (.chain lay (keyTree idx lay) (keyLeaf idx lay) i j) =
            some (otsSlot lay (keyTree idx lay) (keyLeaf idx lay), 20 * i.val) ∧
          ((T (otsSlot lay (keyTree idx lay) (keyLeaf idx lay))).toList.drop (20 * i.val)).take 20 =
            (slotBytes ((Graph.table pk.parameter (otsSecrets f pk.parameter seed)
              (ftsSecrets f pk.parameter seed) sur).cell ⟨_, h⟩ v) 0)) ∨
        ∃ hj0 : 0 < j.val, (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
            (ftsSecrets f pk.parameter seed) sur).deps ⟨_, h⟩ = {Graph.prev hj0 h} ∧
          Graph.prev hj0 h ∉ Rv ∧
          ¬ (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
            (ftsSecrets f pk.parameter seed) sur).Known Rv (Graph.prev hj0 h) := by
  let := p.params
  intro f pk seed m σ sur idx hagree ⟨hland, lay, hhp⟩
  obtain ⟨hsb, hsh⟩ := shakeFn_bytes p P T
  exact ⟨lay, @hiddenChain_read_gen p.params (@ShakeTable.mk p.params (shakeFn p P T)) P T hsb hsh f pk.parameter seed sur v
    H hagree (consistent_of_agree p H R pk.parameter seed (shakeFn p P T) sur v hagree) idx hland
    lay _ _ hhp⟩

/-- **The unrevealed-FORS-secret branch of `win_classes_agree` is an addressed read of a sealed
undisclosed leaf**, outside the transcript's disclosures (`hiddenSecret_read_gen`). -/
theorem hiddenSecret_read (H : Digests) (P : Private.Word) (T : Private.Table) (R : Private.Bases)
    (o : Output) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let f := keccakFn H R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let sur := surrogates pk.parameter seed
    let rev := disclosed f pk (typedLog p f (shakeFn p P T) Private.zeros o.2)
    (∀ s : Act, H (Graph.cell pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) sur s v) = v s) →
    Fors.HiddenSecretQuery f pk.parameter seed rev (trace f pk m σ) →
    ∃ (idx : Index) (κ : FTree) (lf : FLeaf), lf ∉ rev idx κ ∧
      (∃ x ∈ trace f pk m σ, address x = (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
          (ftsSecrets f pk.parameter seed) sur).cell ⟨.fleaf idx κ lf, trivial⟩ v ∧
        H (address x) = v ⟨.fleaf idx κ lf, trivial⟩) ∧
      keyedRead (.fleaf idx κ lf) = some (forsSlot idx κ, 20 * lf.val) ∧
      ((T (forsSlot idx κ)).toList.drop (20 * lf.val)).take 20 =
        (slotBytes ((Graph.table pk.parameter (otsSecrets f pk.parameter seed)
          (ftsSecrets f pk.parameter seed) sur).cell ⟨.fleaf idx κ lf, trivial⟩ v) 0) ∧
      ∀ Rv : Set Act, LeavesDisclosed Rv rev →
        (⟨.fleaf idx κ lf, trivial⟩ : Act) ∉ Rv ∧
        ¬ (Graph.table pk.parameter (otsSecrets f pk.parameter seed)
          (ftsSecrets f pk.parameter seed) sur).Known Rv ⟨.fleaf idx κ lf, trivial⟩ := by
  let := p.params
  intro f pk seed m σ sur rev hagree hq
  obtain ⟨hsb, hsh⟩ := shakeFn_bytes p P T
  exact @hiddenSecret_read_gen p.params (@ShakeTable.mk p.params (shakeFn p P T)) P T hsb hsh f pk.parameter seed sur v H
    hagree rev _ hq

end profile

end leanSphincs.QuantumGame.Qrom.Assembly
