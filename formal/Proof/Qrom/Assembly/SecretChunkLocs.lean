module

public import Proof.Qrom.Assembly.SecretChunks
public import Proof.Qrom.Assembly.HiddenHit
public import Proof.Quantum.StaticWave.WotsTables

@[expose] public section

/-!
# The secret locations of the private table

Every secret of the private game is one word of the split table (`SecretChunks.split`) at an exact
location:

* `chainLoc l t a i`: the start of chain `i` of the WOTS+C key `(l, t, a)`, word `i` of `otsSlot`;
* `leafLoc hsb idx κ lf`: the secret of FORS leaf `lf` of tree `κ` of instance `idx`, word `lf` of
  `forsSlot` (`hsb : shakeBytes = 20480`: the leaf fits the stream, `shakeBytes_profile`);
* `surLoc level`: the surrogate of a top-layer level, word `surrogateSlot level` of `surSlot`.

The slots are the 22 address bytes of their derivation (`domainSlot`), so they separate by
`keygenDomainFields` injectivity (`domainSlot_inj`): the locations are injective in all their
indices (`chainLoc_inj`, `leafLoc_inj`, `surLoc_inj`) and pairwise disjoint (`chainLoc_ne_leafLoc`,
`chainLoc_ne_surLoc`, `leafLoc_ne_surLoc`; a fortiori from the eight boundary surrogates of the
standard profile).

At the proofs' SHAKE256 table `StaticWave.Wots.shakeTable P T` (any parameter, any seed, in
particular `privSeed`), the secret read from a location is its word (`chain_secret`, `fors_secret`,
`sur_secret`; `otsT_eq`, `ftsT_eq`, `surT_eq` for the structural table `Qrom.Graph.tableT`):
`secret = digestOf (split T loc)`. `HiddenHit.keyedRead` is the location map `locOf` at byte offsets
(`keyedRead_eq`), so the keyed cell carries the word of its location (`locOf_mem`), and a fixed
digest is met by the word of a location with probability `2^-160` (`frac_digest_le`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Chunks

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security Concrete Completeness GraphCorrectness Graph
open scoped ENNReal

variable [Params]

/-! ## Bounds -/

theorem chain_lt (i : ChainIndex) : i.val < 1024 := by
  have := i.isLt
  have := numChains_eq
  omega

theorem leaf_lt (hsb : shakeBytes = 20480) (lf : FLeaf) : lf.val < 1024 := by
  have := slice_bound_fleaf hsb lf
  omega

theorem surrogateSlot_lt_word (level : Fin maxLayerHeight) : surrogateSlot level.val < 1024 := by
  have := surrogateSlot_lt level
  have := maxLayerHeight_le_32
  omega

/-- Both profiles read 20,480 bytes of SHAKE256. -/
theorem shakeBytes_profile (p : Profile) : @shakeBytes p.params = 20480 := by
  let := p.params
  have := shakeOutputBits_eq p
  unfold shakeOutputBits at this
  omega

/-! ## Slots -/

theorem surrogates_type_ne :
    (keygenDomainFields .surrogates).type ≠ (keygenDomainFields .keys).type := by
  simp only [keygenDomainFields, treeFields, globalFields]
  decide

/-- The private slot of the surrogates of the top layer. -/
def surSlot : Private.Slot := domainSlot .surrogates surrogates_type_ne

/-- **Slots name their derivation domain**: the address bytes of a slot are injective. -/
theorem domainSlot_inj {d d' : KeygenDomain}
    {hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type}
    {hd' : (keygenDomainFields d').type ≠ (keygenDomainFields .keys).type}
    (h : domainSlot d hd = domainSlot d' hd') : d = d' := by
  have e := congrArg (fun s : Private.Slot ↦ s.val.toList) h
  simp only [domainSlot, Private.vec_toList] at e
  exact deriveFields_injective (leanSphincs.fieldBytes_injective e)

theorem otsSlot_inj {l l' : Layer} {t t' : TreeIndex} {a a' : LeafIndex} :
    otsSlot l t a = otsSlot l' t' a' ↔ l = l' ∧ t = t' ∧ a = a' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have e : KeygenDomain.ots l t a = .ots l' t' a' := domainSlot_inj h
    cases e
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem forsSlot_inj {idx idx' : Index} {κ κ' : FTree} :
    forsSlot idx κ = forsSlot idx' κ' ↔ idx = idx' ∧ κ = κ' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have e : KeygenDomain.fors idx κ = .fors idx' κ' := domainSlot_inj h
    cases e
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem otsSlot_ne_forsSlot (l : Layer) (t : TreeIndex) (a : LeafIndex) (idx : Index)
    (κ : FTree) : otsSlot l t a ≠ forsSlot idx κ := fun h ↦ by
  have e : KeygenDomain.ots l t a = .fors idx κ := domainSlot_inj h
  cases e

theorem otsSlot_ne_surSlot (l : Layer) (t : TreeIndex) (a : LeafIndex) :
    otsSlot l t a ≠ surSlot := fun h ↦ by
  have e : KeygenDomain.ots l t a = .surrogates := domainSlot_inj h
  cases e

theorem forsSlot_ne_surSlot (idx : Index) (κ : FTree) : forsSlot idx κ ≠ surSlot := fun h ↦ by
  have e : KeygenDomain.fors idx κ = .surrogates := domainSlot_inj h
  cases e

/-! ## Locations -/

/-- The start of chain `i` of the WOTS+C key `(l, t, a)`: word `i` of its slot. -/
def chainLoc (l : Layer) (t : TreeIndex) (a : LeafIndex) (i : ChainIndex) : Loc :=
  (otsSlot l t a, ⟨i.val, chain_lt i⟩)

/-- The secret of FORS leaf `lf` of tree `κ` of instance `idx`: word `lf` of its slot. -/
def leafLoc (hsb : shakeBytes = 20480) (idx : Index) (κ : FTree) (lf : FLeaf) : Loc :=
  (forsSlot idx κ, ⟨lf.val, leaf_lt hsb lf⟩)

/-- The surrogate of a level of the top layer: word `surrogateSlot level` of the surrogates' slot. -/
def surLoc (level : Fin maxLayerHeight) : Loc :=
  (surSlot, ⟨surrogateSlot level.val, surrogateSlot_lt_word level⟩)

theorem chainLoc_inj {l l' : Layer} {t t' : TreeIndex} {a a' : LeafIndex} {i i' : ChainIndex} :
    chainLoc l t a i = chainLoc l' t' a' i' ↔ l = l' ∧ t = t' ∧ a = a' ∧ i = i' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hs, hi⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl, rfl⟩ := otsSlot_inj.mp hs
    exact ⟨rfl, rfl, rfl, Fin.ext (Fin.mk.inj hi)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem leafLoc_inj (hsb : shakeBytes = 20480) {idx idx' : Index} {κ κ' : FTree}
    {lf lf' : FLeaf} :
    leafLoc hsb idx κ lf = leafLoc hsb idx' κ' lf' ↔ idx = idx' ∧ κ = κ' ∧ lf = lf' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hs, hi⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := forsSlot_inj.mp hs
    exact ⟨rfl, rfl, Fin.ext (Fin.mk.inj hi)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem surLoc_inj {level level' : Fin maxLayerHeight} : surLoc level = surLoc level' ↔ level = level' :=
  ⟨fun h ↦ surrogateSlot_injective (congrArg Fin.val (Prod.mk.inj h).2), fun h ↦ h ▸ rfl⟩

/-- **The chain locations are injective in all four indices.** -/
theorem chainLoc_injective :
    Function.Injective fun x : Layer × TreeIndex × LeafIndex × ChainIndex ↦
      chainLoc x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rintro ⟨l, t, a, i⟩ ⟨l', t', a', i'⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := chainLoc_inj.mp h
  rfl

/-- **The FORS leaf locations are injective in all three indices.** -/
theorem leafLoc_injective (hsb : shakeBytes = 20480) :
    Function.Injective fun x : Index × FTree × FLeaf ↦ leafLoc hsb x.1 x.2.1 x.2.2 := by
  rintro ⟨idx, κ, lf⟩ ⟨idx', κ', lf'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := (leafLoc_inj hsb).mp h
  rfl

theorem surLoc_injective : Function.Injective surLoc := fun _ _ h ↦ surLoc_inj.mp h

theorem chainLoc_ne_leafLoc (hsb : shakeBytes = 20480) (l : Layer) (t : TreeIndex)
    (a : LeafIndex) (i : ChainIndex) (idx : Index) (κ : FTree) (lf : FLeaf) :
    chainLoc l t a i ≠ leafLoc hsb idx κ lf := fun h ↦
  otsSlot_ne_forsSlot l t a idx κ (Prod.mk.inj h).1

/-- **No chain start lies in the surrogates' slot**: in particular at no surrogate. -/
theorem chainLoc_fst_ne_surSlot (l : Layer) (t : TreeIndex) (a : LeafIndex) (i : ChainIndex) :
    (chainLoc l t a i).1 ≠ surSlot :=
  otsSlot_ne_surSlot l t a

/-- **No FORS leaf secret lies in the surrogates' slot**: in particular at no surrogate. -/
theorem leafLoc_fst_ne_surSlot (hsb : shakeBytes = 20480) (idx : Index) (κ : FTree) (lf : FLeaf) :
    (leafLoc hsb idx κ lf).1 ≠ surSlot :=
  forsSlot_ne_surSlot idx κ

theorem chainLoc_ne_surLoc (l : Layer) (t : TreeIndex) (a : LeafIndex) (i : ChainIndex)
    (level : Fin maxLayerHeight) : chainLoc l t a i ≠ surLoc level := fun h ↦
  chainLoc_fst_ne_surSlot l t a i (Prod.mk.inj h).1

theorem leafLoc_ne_surLoc (hsb : shakeBytes = 20480) (idx : Index) (κ : FTree) (lf : FLeaf)
    (level : Fin maxLayerHeight) : leafLoc hsb idx κ lf ≠ surLoc level := fun h ↦
  leafLoc_fst_ne_surSlot hsb idx κ lf (Prod.mk.inj h).1

/-! ## The secret digest of a location -/

/-- The digest of a 20-byte word. -/
def digestOf (w : Private.Word) : Digest := ofBytesLE hashBytes w.toList

theorem bytesLE_digestOf (w : Private.Word) : bytesLE hashBytes (digestOf w) = w.toList :=
  bytesLE_ofBytesLE (by rw [Vector.length_toList, hashBytes_eq])

theorem digestOf_injective : Function.Injective digestOf := fun w w' h ↦
  Vector.toList_inj.mp ((bytesLE_digestOf w).symm.trans ((congrArg _ h).trans (bytesLE_digestOf w')))

theorem eq_digestOf_iff {d : Digest} {w : Private.Word} :
    d = digestOf w ↔ bytesLE hashBytes d = w.toList :=
  ⟨fun h ↦ h ▸ bytesLE_digestOf w,
    fun h ↦ bytesLE_injective (h.trans (bytesLE_digestOf w).symm)⟩

/-- **A fixed digest costs `2^-160`**: the words of a location with that digest. -/
theorem frac_digest_le (d : Digest) :
    ((Finset.univ.filter fun w : Private.Word ↦ digestOf w = d).card : ℝ≥0∞) *
      (Fintype.card Private.Word : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate :=
  frac_injective_le digestOf_injective d

section digest

variable (P : Private.Word) (T : Private.Table)

/-- The proofs' SHAKE256 table returns the private expansion. -/
theorem shakeTable_bytes (hsb : shakeBytes = 20480) (x : HashInput) :
    bytesLE shakeBytes (StaticWave.Wots.shakeTable P T x) =
      Private.expansion P Private.zeros T x 20480 := by
  have hlen : (Private.expansion P Private.zeros T x shakeBytes).length = shakeBytes :=
    Private.length_resize ..
  change bytesLE shakeBytes (ofBytesLE shakeBytes
    (Private.expansion P Private.zeros T x shakeBytes)) = _
  rw [bytesLE_ofBytesLE hlen, hsb]

/-- **A chain start of the proofs' SHAKE table is the word of its location**, at any parameter and
seed. -/
theorem chain_secret (hsb : shakeBytes = 20480) (par : PublicParameter) (seed : MasterSeed)
    (l : Layer) (t : TreeIndex) (a : LeafIndex) (i : ChainIndex) :
    bytesLE hashBytes (secretOf i.val
        (StaticWave.Wots.shakeTable P T (keygenHashInput par (.ots l t a) seed))) =
      (split T (chainLoc l t a i)).toList := by
  let : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  exact (secret_slice P T hsb (shakeTable_bytes P T hsb) par (.ots l t a) (ots_type_ne l t a) seed
    i.val (slice_bound_chain i)).trans (split_toList T (otsSlot l t a) ⟨i.val, chain_lt i⟩).symm

/-- **A FORS leaf secret of the proofs' SHAKE table is the word of its location.** -/
theorem fors_secret (hsb : shakeBytes = 20480) (par : PublicParameter) (seed : MasterSeed)
    (idx : Index) (κ : FTree) (lf : FLeaf) :
    bytesLE hashBytes (secretOf lf.val
        (StaticWave.Wots.shakeTable P T (keygenHashInput par (.fors idx κ) seed))) =
      (split T (leafLoc hsb idx κ lf)).toList := by
  let : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  exact (secret_slice P T hsb (shakeTable_bytes P T hsb) par (.fors idx κ) (fors_type_ne idx κ)
    seed lf.val (slice_bound_fleaf hsb lf)).trans
    (split_toList T (forsSlot idx κ) ⟨lf.val, leaf_lt hsb lf⟩).symm

/-- **A surrogate of the proofs' SHAKE table is the word of its location.** -/
theorem sur_secret (hsb : shakeBytes = 20480) (par : PublicParameter) (seed : MasterSeed)
    (level : Fin maxLayerHeight) :
    bytesLE hashBytes (secretOf (surrogateSlot level.val)
        (StaticWave.Wots.shakeTable P T (keygenHashInput par .surrogates seed))) =
      (split T (surLoc level)).toList := by
  let : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  have hb : 20 * surrogateSlot level.val + 20 ≤ 20480 := by
    have := surrogateSlot_lt_word level
    omega
  exact (secret_slice P T hsb (shakeTable_bytes P T hsb) par .surrogates surrogates_type_ne seed
    _ hb).trans (split_toList T surSlot ⟨_, surrogateSlot_lt_word level⟩).symm

/-! ### The structural table's secrets -/

/-- The chain starts of `Qrom.Graph.tableT` at the proofs' SHAKE table (seed `privSeed` or any). -/
theorem otsT_eq (hsb : shakeBytes = 20480) (seed : MasterSeed) (l : Layer) (t : TreeIndex)
    (a : LeafIndex) (i : ChainIndex) :
    Qrom.Graph.otsT (StaticWave.Wots.shakeTable P T) seed l t a i =
      digestOf (split T (chainLoc l t a i)) :=
  eq_digestOf_iff.mpr (chain_secret P T hsb _ seed l t a i)

/-- The FORS leaf secrets of `Qrom.Graph.tableT` at the proofs' SHAKE table. -/
theorem ftsT_eq (hsb : shakeBytes = 20480) (seed : MasterSeed) (idx : Index) (κ : FTree)
    (lf : FLeaf) :
    Qrom.Graph.ftsT (StaticWave.Wots.shakeTable P T) seed idx κ lf =
      digestOf (split T (leafLoc hsb idx κ lf)) :=
  eq_digestOf_iff.mpr (fors_secret P T hsb _ seed idx κ lf)

/-- The surrogates of `Qrom.Graph.tableT` at the proofs' SHAKE table. -/
theorem surT_eq (hsb : shakeBytes = 20480) (seed : MasterSeed) (level : Fin maxLayerHeight) :
    Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) seed level =
      digestOf (split T (surLoc level)) :=
  eq_digestOf_iff.mpr (sur_secret P T hsb _ seed level)

/-- The secrets of the scheme (`Completeness.otsSecret`, any Keccak `f`, parameter and seed) at the
proofs' SHAKE table. -/
theorem otsSecrets_eq (hsb : shakeBytes = 20480) (f : QueryImpl HashSpec Id)
    (par : PublicParameter) (seed : MasterSeed) (l : Layer) (t : TreeIndex) (a : LeafIndex)
    (i : ChainIndex) :
    letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
    otsSecrets f par seed l t a i = digestOf (split T (chainLoc l t a i)) := by
  let : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  change Completeness.otsSecret f par l t a seed i = _
  rw [Completeness.otsSecret_eq]
  exact eq_digestOf_iff.mpr (chain_secret P T hsb par seed l t a i)

theorem ftsSecrets_eq (hsb : shakeBytes = 20480) (f : QueryImpl HashSpec Id)
    (par : PublicParameter) (seed : MasterSeed) (idx : Index) (κ : FTree) (lf : FLeaf) :
    letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
    ftsSecrets f par seed idx κ lf = digestOf (split T (leafLoc hsb idx κ lf)) := by
  let : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  change Completeness.forsSecretValue f par idx κ seed lf = _
  rw [Completeness.forsSecretValue_eq]
  exact eq_digestOf_iff.mpr (fors_secret P T hsb par seed idx κ lf)

theorem surrogates_eq (hsb : shakeBytes = 20480) (par : PublicParameter) (seed : MasterSeed)
    (level : Fin maxLayerHeight) :
    letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
    GraphCorrectness.surrogates par seed level = digestOf (split T (surLoc level)) :=
  eq_digestOf_iff.mpr (sur_secret P T hsb par seed level)

end digest

/-! ## The pullback of `keyedRead` -/

/-- The location a sealed (keyed) position reads: a chain start or a FORS leaf secret. -/
def locOf (hsb : shakeBytes = 20480) : Position → Option Loc
  | .chain l t a i j => if j.val = 0 then some (chainLoc l t a i) else none
  | .fleaf idx κ lf => some (leafLoc hsb idx κ lf)
  | _ => none

/-- **`keyedRead` is the location map at byte offsets.** -/
theorem keyedRead_eq (hsb : shakeBytes = 20480) (s : Position) :
    keyedRead s = (locOf hsb s).map fun c ↦ (c.1, 20 * c.2.val) := by
  cases s with
  | chain l t a i j =>
      by_cases hj : j.val = 0
      · simp [keyedRead, locOf, hj, chainLoc]
      · simp [keyedRead, locOf, hj]
  | fleaf idx κ lf => rfl
  | leaf => rfl
  | node => rfl
  | fnode => rfl
  | froots => rfl

theorem keyedRead_of_locOf (hsb : shakeBytes = 20480) {s : Position} {c : Loc}
    (h : locOf hsb s = some c) : keyedRead s = some (c.1, 20 * c.2.val) := by
  rw [keyedRead_eq hsb, h]
  rfl

theorem locOf_of_keyedRead (hsb : shakeBytes = 20480) {s : Position} {sl : Private.Slot} {o : ℕ}
    (h : keyedRead s = some (sl, o)) : ∃ c, locOf hsb s = some c ∧ c.1 = sl ∧ 20 * c.2.val = o := by
  rw [keyedRead_eq hsb] at h
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c, hc, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

/-- The located slice of a keyed read is the word of the location. -/
theorem keyedRead_slice (hsb : shakeBytes = 20480) (T : Private.Table) {s : Position}
    {sl : Private.Slot} {o : ℕ} (h : keyedRead s = some (sl, o)) :
    ∃ c, locOf hsb s = some c ∧ ((T sl).toList.drop o).take 20 = (split T c).toList := by
  obtain ⟨c, hc, rfl, rfl⟩ := locOf_of_keyedRead hsb h
  exact ⟨c, hc, (split_toList T c.1 c.2).symm⟩

/-- **The cell of a keyed position carries the word of its location** (`HiddenHit.keyedRead_mem`),
at any SHAKE table of the private expansion. -/
theorem locOf_mem [ShakeTable] (P : Private.Word) (T : Private.Table) (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (s : Act) {c : Loc}
    (h : locOf hsb s.1 = some c) :
    (split T c).toList =
      slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell s v) 0 :=
  (split_toList T c.1 c.2).trans
    (@keyedRead_mem _ _ P T hsb hsh f par seed sur v s _ _ (keyedRead_of_locOf hsb h))

/-- `locOf_mem` at the proofs' SHAKE table `StaticWave.Wots.shakeTable P T`. -/
theorem locOf_mem_shakeTable (P : Private.Word) (T : Private.Table) (hsb : shakeBytes = 20480)
    (f : QueryImpl HashSpec Id) (par : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (s : Act) {c : Loc}
    (h : locOf hsb s.1 = some c) :
    letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
    (split T c).toList =
      slotBytes ((Graph.table par (otsSecrets f par seed) (ftsSecrets f par seed) sur).cell s v) 0 :=
  letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  locOf_mem P T hsb (shakeTable_bytes P T hsb) f par seed sur v s h

/-- **Distinct keyed positions read distinct locations.** -/
theorem locOf_injective (hsb : shakeBytes = 20480) {s s' : Position} {c : Loc}
    (h : locOf hsb s = some c) (h' : locOf hsb s' = some c) : s = s' := by
  cases s with
  | chain l t a i j =>
      cases s' with
      | chain l' t' a' i' j' =>
          simp only [locOf] at h h'
          split at h
          · split at h'
            · rename_i hj hj'
              obtain ⟨rfl, rfl, rfl, rfl⟩ := chainLoc_inj.mp ((Option.some.inj h).trans
                (Option.some.inj h').symm)
              rw [Fin.ext (hj.trans hj'.symm)]
            · cases h'
          · cases h
      | fleaf idx κ lf =>
          simp only [locOf] at h h'
          split at h
          · exact absurd ((Option.some.inj h).trans (Option.some.inj h').symm)
              (chainLoc_ne_leafLoc hsb l t a i idx κ lf)
          · cases h
      | _ => simp [locOf] at h'
  | fleaf idx κ lf =>
      cases s' with
      | chain l t a i j =>
          simp only [locOf] at h h'
          split at h'
          · exact absurd ((Option.some.inj h').trans (Option.some.inj h).symm)
              (chainLoc_ne_leafLoc hsb l t a i idx κ lf)
          · cases h'
      | fleaf idx' κ' lf' =>
          simp only [locOf] at h h'
          obtain ⟨rfl, rfl, rfl⟩ := (leafLoc_inj hsb).mp ((Option.some.inj h).trans
            (Option.some.inj h').symm)
          rfl
      | _ => simp [locOf] at h'
  | _ => simp [locOf] at h

/-- No keyed position reads a surrogate. -/
theorem locOf_ne_surLoc (hsb : shakeBytes = 20480) {s : Position} {c : Loc}
    (h : locOf hsb s = some c) (level : Fin maxLayerHeight) : c ≠ surLoc level := by
  cases s with
  | chain l t a i j =>
      simp only [locOf] at h
      split at h
      · cases h
        exact chainLoc_ne_surLoc l t a i level
      · cases h
  | fleaf idx κ lf =>
      cases h
      exact leafLoc_ne_surLoc hsb idx κ lf level
  | _ => simp [locOf] at h

end leanSphincs.QuantumGame.Qrom.Assembly.Chunks

end
