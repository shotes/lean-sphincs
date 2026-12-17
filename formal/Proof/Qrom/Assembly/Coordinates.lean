module

public import Proof.Quantum.StaticWave.SecretPlan
public import Proof.Qrom.Assembly.MassSources
public import Proof.Qrom.Assembly.GraphHonest

@[expose] public section

/-!
# The coordinates of the private structural table and their one-source conditions

The hidden values of the private QROM game, split as in `GraphSigner.splitEquiv`: the coordinates
`Coord = Graph.Act ⊕ Chunks.Loc` carry the digest response of each retained position (`.inl`) and
each 20-byte word of the private table (`.inr`), `Val` their values. A combined value `v` gives the
table rows `rows v` and the private table `tab v` (`splitEquiv_symm`, `assign_rows_tab`), hence the
structural table of the private game `Graph.tableT (Wots.shakeTable P (tab v)) Wots.privSeed`
(`Graph.Tg`, `cellOf_eq_Tg`) and its cells `cellOf P v s`.

* **The read set** `rd hsb s`: the retained children of `s` (`.inl`) and the location of the
  secret it is keyed by (`Chunks.locOf`, `.inr`). The surrogates of pruned children are public and
  not read (`surLoc_not_mem_rd`).
* **The cells carry their reads**: each child through `Graph.carriedBytes` (`carriedBytes_cellOf`),
  the keyed word in payload slot `0` (`slotBytes_cellOf_keyed`); the address map `Graph.posOf`
  reads the position off the cell (`posOf_cellOf`).
* **The sets** `F z t` (`mem_F_cellOf`): the responses with the carried truncation for a child, the
  words with the bytes of slot `0` for a location; each weighs at most `2^-160` of its coordinate
  (`frac_F_le`).
* **The sources** (`sources`): `Mass.oneSources` at `κ = hiddenRate` for this field, given only
  the cover of the hidden set by cells and the invariant's undisclosed read.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Coordinates

open Private StaticWave GraphSigner Chunks Qrom.Graph QuantumBridge Security Security.Graph Concrete
  Completeness _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
open scoped ENNReal

/-! ## Finite fields -/

instance fintypeField {J : Type} {V : J → Type} [∀ j, Fintype (V j)] :
    ∀ s : J ⊕ Loc, Fintype (Field V s)
  | .inl j => inferInstanceAs (Fintype (V j))
  | .inr _ => inferInstanceAs (Fintype Word)

instance decEqField {J : Type} {V : J → Type} [∀ j, DecidableEq (V j)] :
    ∀ s : J ⊕ Loc, DecidableEq (Field V s)
  | .inl j => inferInstanceAs (DecidableEq (V j))
  | .inr _ => inferInstanceAs (DecidableEq Word)

instance nonemptyField {J : Type} {V : J → Type} [∀ j, Nonempty (V j)] :
    ∀ s : J ⊕ Loc, Nonempty (Field V s)
  | .inl j => inferInstanceAs (Nonempty (V j))
  | .inr _ => ⟨Vector.replicate 20 0⟩

section params

variable [Params]

/-- The hidden coordinates: a retained position's response or a word of the private table. -/
abbrev Coord := Act ⊕ Loc

/-- The values of the coordinates. -/
abbrev Val := Field fun _ : Act ↦ DigestResponse

/-- The table rows of a combined value. -/
def rows (v : (t : Coord) → Val t) : Act → DigestResponse := fun c ↦ v (.inl c)

/-- The private table of a combined value. -/
def tab (v : (t : Coord) → Val t) : Table := Chunks.split.symm fun c ↦ v (.inr c)

theorem splitEquiv_symm (v : (t : Coord) → Val t) :
    (splitEquiv fun _ : Act ↦ DigestResponse).symm v = (rows v, tab v) := rfl

theorem assign_rows_tab (v : (t : Coord) → Val t) : assign (rows v) (tab v) = v :=
  (splitEquiv fun _ : Act ↦ DigestResponse).apply_symm_apply v

theorem split_tab (v : (t : Coord) → Val t) (c : Loc) : Chunks.split (tab v) c = v (.inr c) :=
  congrFun (Chunks.split.apply_symm_apply fun c ↦ v (.inr c)) c

/-! ## The cells -/

variable (P : Word)

/-- The structural table of the private game at the combined value `v`. -/
noncomputable def tableOf (v : (t : Coord) → Val t) : Stopped.RankedTable Act Address DigestResponse :=
  tableT (Wots.shakeTable P (tab v)) Wots.privSeed

/-- The cell of the retained position `s` at the combined value `v`. -/
noncomputable def cellOf (v : (t : Coord) → Val t) (s : Act) : Address :=
  (tableOf P v).cell s (rows v)

theorem tableOf_eq (v : (t : Coord) → Val t) :
    tableOf P v = table (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
      (otsT (Wots.shakeTable P (tab v)) Wots.privSeed) (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
      (surT (Wots.shakeTable P (tab v)) Wots.privSeed) := rfl

/-- **The position is read off the cell.** -/
theorem posOf_cellOf (v : (t : Coord) → Val t) (s : Act) : posOf (cellOf P v s) = some s :=
  posOf_cell (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (otsT (Wots.shakeTable P (tab v)) Wots.privSeed) (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (surT (Wots.shakeTable P (tab v)) Wots.privSeed) s (rows v)

/-! ## The read set -/

variable (hsb : shakeBytes = 20480)

/-- **The hidden coordinates read by a position**: its retained children and the location of its
secret. -/
noncomputable def rd (s : Act) : Finset Coord :=
  (Finset.univ.filter fun c : Act ↦ c.1 ∈ s.1.children).disjSum (locOf hsb s.1).toFinset

theorem inl_mem_rd {s c : Act} : Sum.inl c ∈ rd hsb s ↔ c.1 ∈ s.1.children := by
  simp [rd]

theorem inr_mem_rd {s : Act} {c : Loc} : Sum.inr c ∈ rd hsb s ↔ locOf hsb s.1 = some c := by
  simp [rd]

theorem inl_mem_rd_iff_deps (v : (t : Coord) → Val t) {s c : Act} :
    Sum.inl c ∈ rd hsb s ↔ c ∈ (tableOf P v).deps s :=
  (inl_mem_rd hsb).trans (mem_deps (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (otsT (Wots.shakeTable P (tab v)) Wots.privSeed) (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (surT (Wots.shakeTable P (tab v)) Wots.privSeed)).symm

/-- **The surrogates are not read**: they are public. -/
theorem surLoc_not_mem_rd (s : Act) (level : Fin maxLayerHeight) :
    Sum.inr (surLoc level) ∉ rd hsb s := fun h ↦
  locOf_ne_surLoc hsb ((inr_mem_rd hsb).mp h) level rfl

/-! ## The cells carry their reads -/

/-- **A cell carries each child**: the low 20 bytes of its response. -/
theorem carriedBytes_cellOf (v : (t : Coord) → Val t) {s c : Act} (hc : Sum.inl c ∈ rd hsb s) :
    carriedBytes (cellOf P v s) c = (bytesLE 32 (out (v (.inl c)))).take 20 :=
  carriedBytes_cell' (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (otsT (Wots.shakeTable P (tab v)) Wots.privSeed) (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
    (surT (Wots.shakeTable P (tab v)) Wots.privSeed) s (rows v) c
    ((inl_mem_rd_iff_deps P hsb v).mp hc)

/-- **A keyed cell carries its word** in payload slot `0`. -/
theorem slotBytes_cellOf_keyed (v : (t : Coord) → Val t) {s : Act} {c : Loc}
    (hc : Sum.inr c ∈ rd hsb s) : slotBytes (cellOf P v s) 0 = (v (.inr c)).toList := by
  rw [← split_tab v c]
  obtain ⟨s, hs⟩ := s
  have h := (inr_mem_rd hsb).mp hc
  cases s with
  | chain l t a i j =>
    simp only [locOf] at h
    split at h
    · rename_i hj
      cases h
      rw [← bytesLE_digestOf, ← otsT_eq P (tab v) hsb Wots.privSeed l t a i]
      exact slotBytes_chain_zero (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
        (otsT (Wots.shakeTable P (tab v)) Wots.privSeed)
        (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
        (surT (Wots.shakeTable P (tab v)) Wots.privSeed) hj hs (rows v)
    · cases h
  | fleaf idx κ lf =>
    cases h
    rw [← bytesLE_digestOf, ← ftsT_eq P (tab v) hsb Wots.privSeed idx κ lf]
    exact slotBytes_fleaf (parT (Wots.shakeTable P (tab v)) Wots.privSeed)
      (otsT (Wots.shakeTable P (tab v)) Wots.privSeed)
      (ftsT (Wots.shakeTable P (tab v)) Wots.privSeed)
      (surT (Wots.shakeTable P (tab v)) Wots.privSeed) hs (rows v)
  | leaf => cases h
  | node => cases h
  | fnode => cases h
  | froots => cases h

/-! ## The sets of the reads -/

/-- **The values of a read coordinate the cell `z` fixes**: the responses with the carried
truncation for a child, the words with the bytes of slot `0` for a location. A function of `z`. -/
noncomputable def F (z : Address) : (t : Coord) → Finset (Val t)
  | .inl c => carry z c
  | .inr _ => Finset.univ.filter fun w : Word ↦ w.toList = slotBytes z 0

/-- **Each read coordinate lies in the set its cell fixes.** -/
theorem mem_F_cellOf (v : (t : Coord) → Val t) (s : Act) :
    ∀ t ∈ rd hsb s, v t ∈ F (cellOf P v s) t := by
  rintro (c | c) hc
  · show v (.inl c) ∈ carry (cellOf P v s) c
    simp only [carry, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (carriedBytes_cellOf P hsb v hc).symm
  · show v (.inr c) ∈ Finset.univ.filter fun w : Word ↦ w.toList = slotBytes (cellOf P v s) 0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (slotBytes_cellOf_keyed P hsb v hc).symm

/-- **Each read set weighs `2^-160`** of its coordinate. -/
theorem frac_F_le (z : Address) :
    ∀ t : Coord, ((F z t).card : ℝ≥0∞) * (Fintype.card (Val t) : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate
  | .inl c => by
    rw [← Mass.rate_eq]
    change ((carry z c).card : ℝ≥0∞) * (Fintype.card DigestResponse : ℝ≥0∞)⁻¹ ≤ _
    gcongr
    exact_mod_cast card_carry_le z c
  | .inr _ => frac_bytes_le (slotBytes z 0)

/-! ## The sources -/

section sources

variable {X S M' : Type}

/-- **The one-source conditions for the private structural table**: with the hidden cells
covered by cells (`hH`) and, on the invariant, a cell that is not hardwired having an undisclosed
read (`hinv`), the hidden cells have sources of weight `2^-160` per call. -/
noncomputable def sources (lab : HwReg X Address (Finset S × M') → Finset Coord)
    (Inv : ((t : Coord) → Val t) → HwReg X Address (Finset S × M') → Prop)
    (Hhv : ((t : Coord) → Val t) → Set Address)
    (hH : ∀ v z, z ∈ Hhv v → ∃ s, cellOf P v s = z)
    (hinv : ∀ v r s, Inv v r → r.2.1.1 (cellOf P v s) = none → ∃ t ∈ rd hsb s, t ∉ lab r) :
    Mass.Sources X Address S M' Coord Val lab Inv Hhv (fun _ ↦ ∅) (fun _ ↦ ∅) Mass.hiddenRate :=
  Mass.oneSources X Address S M' Coord Val lab Inv Hhv Mass.hiddenRate (cellOf P) posOf (rd hsb) F
    hH (posOf_cellOf P) (mem_F_cellOf P hsb) hinv frac_F_le

end sources

end params

/-- The cells are those of the private game's table `Graph.Tg` of the profile `p`. -/
theorem cellOf_eq_Tg (p : Spec.Profile) (P : Word) :
    letI := p.params
    ∀ (v : (t : Coord) → Val t) (s : Act), cellOf P v s = (Tg p P (tab v)).cell s (rows v) :=
  fun _ _ ↦ rfl

end leanSphincs.QuantumGame.Qrom.Assembly.Coordinates

end
