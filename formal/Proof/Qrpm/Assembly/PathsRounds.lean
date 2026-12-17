module

public import Proof.Quantum.Stopped.Canonical
public import Proof.Qrpm.Assembly.PathsTable
public import Proof.Qrpm.Assembly.PathsBlocks

@[expose] public section

/-!
# The structural rounds of leanSPHINCS and the reparametrization of `h`

D's canonical table (`Stopped.Canonical.table P ots fts`) hashes at each structural position `s`
the tweakable input `canonicalGraphInput P ots fts s v`. Against `φ = spongePerm (h, k, k') π`
that call is a path of `nBlk s` rounds (`Round`). Fix `(π, k, k')`. With round output rates
`y : Round → X` as coordinates, position `s` carries the label `lab M y s`, the first 256 bits of
its last output rate, or an external label `M.ovr s` (the standard profile's ten public
surrogates, or any pruned node); round `j` of `s` is entered at `entr M π k k' y s j` and its `h`
cell is the capacity after it. This is a masked table (`table`) of `h : Z → X`: the output rate is
the `k'`-cell's rate plus `h` at the `h` cell.

* **Cover** (`enter_bl`, `spongeHash_bl`): the actual transformed sponge on the actual input of
  every position runs through exactly these rounds, at the table `tab h`; so D's canonical table
  agrees with the labels at every position that is not external (`agrees_lab`), and with no
  external position `(Canonical.table P ots fts).tab` of the actual Keccak-256 is the labels
  (`canonical_tab`, `canonical_tab_keccak` for the public permutation `σ`).
* **Reparametrization** (`labels_fillV`): on the mask `Inj y` (the `h` cells of all rounds are
  distinct) the function `fillV y h` has honest labels exactly `lab M y`: every WOTS+C, tree and
  FORS label, hence the root, is a function of `y` and the private material alone, while
  `(π, k, k')` stay free.
* **The averaged statement** (`avg_perm_le`): a test `F ≤ 1` of the uniform permutation is at most
  the average over `(π, k, k')`, the uniform coordinates `y` on the mask and the uniform rest of
  `h`, plus the mask's bad mass `maskBad`, an average of `y`-coordinate events only.
-/

namespace leanSphincs.QuantumGame.Qrpm.Paths

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

variable [Params]

/-- The private material of D's canonical table, and the external labels (surrogates). -/
structure Mat where
  P : PublicParameter
  ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest
  fts : ForsSecrets
  /-- External labels: positions whose label is given rather than computed. -/
  ovr : Position → Option HashOutput

/-- A round of the path of a structural position. -/
abbrev Round := {r : Position × Fin 7 // r.2.val < nBlk r.1}

theorem nBlk_pos (s : Position) : 0 < nBlk s := Nat.succ_pos _

/-- The last round of a position. -/
def lastR (s : Position) : Round :=
  ⟨(s, ⟨nBlk s - 1, by have := nBlk_le s; omega⟩), by have := nBlk_pos s; simp; omega⟩

/-- The rank of a round: children's rounds and earlier rounds come first. -/
def rk (r : Round) : ℕ := 8 * r.1.1.depth + r.1.2.val

theorem rk_lastR_lt {c s : Position} (h : c.depth < s.depth) (j : ℕ) : rk (lastR c) < 8 * s.depth + j := by
  have := nBlk_le c
  simp only [rk, lastR]
  omega

variable (M : Mat)

/-- The labels: external, or the first 256 bits of the position's last output rate. -/
def lab (y : Round → X) : CanonicalGraphLabels := fun s ↦ (M.ovr s).getD (out256 (y (lastR s)))

/-- The blocks of the actual input of `s` at the labels. -/
def bl (y : Round → X) (s : Position) : List X :=
  blocks (canonicalGraphInput M.P M.ots M.fts s (lab M y))

theorem length_bl (y : Round → X) (s : Position) : (bl M y s).length = nBlk s :=
  length_blocks_cell _ _ _ _ _

/-- The output rate of round `j` of `s` (`0` past the last round). -/
def yAt (y : Round → X) (s : Position) (j : ℕ) : X :=
  if h : j < nBlk s then y ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), h⟩ else 0

variable (π : Equiv.Perm (X × Z)) (k k' : X → Z)

/-- The state entering round `j` of `s`. -/
def entr (y : Round → X) (s : Position) : ℕ → X × Z
  | 0 => ((bl M y s).getD 0 0, 0)
  | j + 1 => (yAt y s j + (bl M y s).getD (j + 1) 0, cap π k k' (entr y s j))

theorem bl_congr {y y' : Round → X} {s : Position}
    (hy : ∀ r : Round, rk r < 8 * s.depth → y r = y' r) : bl M y s = bl M y' s := by
  refine congrArg blocks (canonicalGraphInput_congr M.P M.ots M.fts s _ _ fun c hc ↦ ?_)
  have e := hy (lastR c) (by simpa using rk_lastR_lt (Position.depth_lt_of_mem_children hc) 0)
  simp only [lab, e]

theorem entr_congr {y y' : Round → X} (s : Position) :
    ∀ j, (∀ r : Round, rk r < 8 * s.depth + j → y r = y' r) →
      entr M π k k' y s j = entr M π k k' y' s j
  | 0, hy => by
    rw [entr, entr, bl_congr M fun r hr ↦ hy r (by omega)]
  | j + 1, hy => by
    have hj : yAt y s j = yAt y' s j := by
      unfold yAt
      split_ifs with h
      · exact hy _ (by simp [rk])
      · rfl
    rw [entr, entr, hj, bl_congr M fun r hr ↦ hy r (by omega),
      entr_congr s j fun r hr ↦ hy r (by omega)]

/-- **The structural rounds as a masked table of `h`.** -/
noncomputable def table : MaskTable Round Z X where
  cell r y := cap π k k' (entr M π k k' y r.1.1 r.1.2.val)
  off r y := (mid π k (entr M π k k' y r.1.1 r.1.2.val)).1
  pre r' r := rk r' < rk r
  wf := (measure rk).wf
  dep r y y' h := by
    have e := entr_congr M π k k' r.1.1 r.1.2.val fun r' hr' ↦ h r' hr'
    exact ⟨by rw [e], by rw [e]⟩

/-! ## Cover -/

variable (h : Z → X)

theorem tab_round (r : Round) :
    (table M π k k').tab h r =
      (mid π k (entr M π k k' ((table M π k k').tab h) r.1.1 r.1.2.val)).1 +
        h (cap π k k' (entr M π k k' ((table M π k k').tab h) r.1.1 r.1.2.val)) :=
  (table M π k k').tab_eq h r

/-- **The actual path of every position runs through its rounds.** -/
theorem enter_bl (s : Position) : ∀ j, j < nBlk s →
    enter (spongePerm (h, k, k') π) (bl M ((table M π k k').tab h) s) j =
      entr M π k k' ((table M π k k').tab h) s j
  | 0, _ => by rw [enter_zero, entr]
  | j + 1, hj => by
    have hl : j < (bl M ((table M π k k').tab h) s).length := by rw [length_bl]; omega
    have ih := enter_bl s j (by omega)
    rw [enter, absorb_take_succ_eq π h k k' hl, ih, entr]
    have hy : yAt ((table M π k k').tab h) s j =
        (mid π k (entr M π k k' ((table M π k k').tab h) s j)).1 +
          h (cap π k k' (entr M π k k' ((table M π k k').tab h) s j)) := by
      rw [yAt, dite_eq_left (by omega), tab_round]
    rw [hy]

theorem spongeHash_bl (s : Position) :
    spongeHash (spongePerm (h, k, k') π) (bl M ((table M π k k').tab h) s) =
      (table M π k k').tab h (lastR s) := by
  have hn := nBlk_pos s
  have hl : nBlk s - 1 < (bl M ((table M π k k').tab h) s).length := by rw [length_bl]; omega
  rw [spongeHash, ← List.take_length (l := bl M _ s), length_bl,
    show nBlk s = nBlk s - 1 + 1 by omega, absorb_take_succ_eq π h k k' hl,
    enter_bl M π k k' h s _ (by omega), tab_round]
  rfl

/-- The actual Keccak-256 of the transformed sponge, as a function of hash inputs. -/
def spongeKeccak (φ : Equiv.Perm (X × Z)) (x : HashInput) : HashOutput :=
  out256 (spongeHash φ (blocks x))

/-- **D's canonical table agrees with the labels off the external positions.** -/
theorem agrees_lab (s : Position) (hs : M.ovr s = none) :
    spongeKeccak (spongePerm (h, k, k') π)
        (canonicalGraphInput M.P M.ots M.fts s (lab M ((table M π k k').tab h))) =
      lab M ((table M π k k').tab h) s := by
  rw [spongeKeccak, show blocks _ = bl M ((table M π k k').tab h) s from rfl, spongeHash_bl, lab,
    hs]
  rfl

theorem canonical_tab (hM : ∀ s, M.ovr s = none) :
    (Stopped.Canonical.table M.P M.ots M.fts).tab (spongeKeccak (spongePerm (h, k, k') π)) =
      lab M ((table M π k k').tab h) :=
  Stopped.RankedTable.tab_eq_of_agrees _ fun s ↦ agrees_lab M π k k' h s (hM s)

/-- The public permutation of the decomposition, on the Keccak state. -/
def sigmaOf (φ : Equiv.Perm (X × Z)) : Equiv.Perm Model.KeccakState :=
  keccakStateEquiv.permCongr.symm φ

theorem spongeView_sigmaOf (φ : Equiv.Perm (X × Z)) : spongeView (sigmaOf φ) = φ :=
  keccakStateEquiv.permCongr.apply_symm_apply φ

theorem keccakOf_sigmaOf (φ : Equiv.Perm (X × Z)) (x : HashInput) :
    Spec.keccakOf (sigmaOf φ) x = spongeKeccak φ x := by
  rw [keccakOf_eq_hashBits, hashBits_eq_spongeHash, spongeView_sigmaOf]
  rfl

theorem canonical_tab_keccak (hM : ∀ s, M.ovr s = none) :
    (Stopped.Canonical.table M.P M.ots M.fts).tab
        (fun x ↦ Spec.keccakOf (sigmaOf (spongePerm (h, k, k') π)) x) =
      lab M ((table M π k k').tab h) := by
  simp only [keccakOf_sigmaOf]
  exact canonical_tab M π k k' h hM

/-! ## Reparametrization -/

/-- **On the mask the honest labels are the coordinates' labels.** -/
theorem labels_fillV {y : Round → X} (hy : (table M π k k').Inj y) (s : Position)
    (hs : M.ovr s = none) :
    spongeKeccak (spongePerm ((table M π k k').fillV y h, k, k') π)
        (canonicalGraphInput M.P M.ots M.fts s (lab M y)) = lab M y s := by
  have e := agrees_lab M π k k' ((table M π k k').fillV y h) s hs
  rwa [MaskTable.tab_fillV hy] at e

theorem canonical_fillV {y : Round → X} (hy : (table M π k k').Inj y) (hM : ∀ s, M.ovr s = none) :
    (Stopped.Canonical.table M.P M.ots M.fts).tab
        (fun x ↦ Spec.keccakOf (sigmaOf (spongePerm ((table M π k k').fillV y h, k, k') π)) x) =
      lab M y := by
  rw [canonical_tab_keccak M π k k' _ hM, MaskTable.tab_fillV hy]

/-- The mask's bad mass: some two rounds' `h` cells meet, for uniform coordinates `y`. -/
noncomputable def maskBad : ℝ≥0∞ :=
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
    avg fun y : Round → X ↦ flag (¬(table M π k k').Inj y)

theorem avg_fst_perm (G : Equiv.Perm (X × Z) → ℝ≥0∞) :
    avg (fun q : Equiv.Perm (X × Z) × SpongeKeys X Z ↦ G q.1) = avg G := by
  rw [avg_prod]
  exact avg_congr fun φ ↦ avg_const (G φ)

theorem avg_spongePerm (G : Equiv.Perm (X × Z) → ℝ≥0∞) :
    avg (fun ω : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ G (spongePerm ω.1 ω.2)) =
      avg (fun q : Equiv.Perm (X × Z) × SpongeKeys X Z ↦ G q.1) :=
  avg_equiv (spongePermEquiv X Z) (fun q ↦ G q.1)

theorem avg_perm (F : Equiv.Perm Model.KeccakState → ℝ≥0∞) :
    avg F = avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
      avg fun h : Z → X ↦ F (sigmaOf (spongePerm (h, k, k') π)) := by
  calc avg F = avg (fun φ : Equiv.Perm (X × Z) ↦ F (sigmaOf φ)) :=
        (avg_equiv keccakStateEquiv.permCongr.symm F).symm
    _ = avg (fun q : Equiv.Perm (X × Z) × SpongeKeys X Z ↦ F (sigmaOf q.1)) :=
        (avg_fst_perm fun φ ↦ F (sigmaOf φ)).symm
    _ = avg (fun ω : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ F (sigmaOf (spongePerm ω.1 ω.2))) :=
        (avg_spongePerm fun φ ↦ F (sigmaOf φ)).symm
    _ = avg (fun t : SpongeKeys X Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
          F (sigmaOf (spongePerm t π))) :=
        avg_prod (fun ω : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ F (sigmaOf (spongePerm ω.1 ω.2)))
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun t : SpongeKeys X Z ↦
          F (sigmaOf (spongePerm t π))) :=
        avg_comm (fun (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) ↦ F (sigmaOf (spongePerm t π)))
    _ = _ := avg_congr fun π ↦ by
        calc avg (fun t : SpongeKeys X Z ↦ F (sigmaOf (spongePerm t π)))
            = avg (fun h : Z → X ↦ avg fun kk : (X → Z) × (X → Z) ↦
                F (sigmaOf (spongePerm (h, kk) π))) :=
              avg_prod (fun t : SpongeKeys X Z ↦ F (sigmaOf (spongePerm t π)))
          _ = avg (fun kk : (X → Z) × (X → Z) ↦ avg fun h : Z → X ↦
                F (sigmaOf (spongePerm (h, kk) π))) :=
              avg_comm (fun (h : Z → X) (kk : (X → Z) × (X → Z)) ↦
                F (sigmaOf (spongePerm (h, kk) π)))
          _ = _ := avg_prod (fun kk : (X → Z) × (X → Z) ↦ avg fun h : Z → X ↦
                F (sigmaOf (spongePerm (h, kk) π)))

/-- **The reparametrized permutation average.** A test `F ≤ 1` of the uniform permutation is at
most its average over `(π, k, k')`, uniform labels coordinates `y` on the mask and the rest of
`h`, plus the mask's bad mass. -/
theorem avg_perm_le (F : Equiv.Perm Model.KeccakState → ℝ≥0∞) (hF : ∀ σ, F σ ≤ 1) :
    avg F ≤ (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
        avg fun y : Round → X ↦ flag ((table M π k k').Inj y) *
          avg fun h : Z → X ↦ F (sigmaOf (spongePerm ((table M π k k').fillV y h, k, k') π))) +
      maskBad M := by
  rw [avg_perm, maskBad, ← avg_add]
  refine avg_mono fun π ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k' ↦ ?_
  set T := table M π k k'
  have split : ∀ h : Z → X, F (sigmaOf (spongePerm (h, k, k') π)) ≤
      flag (T.Inj (T.tab h)) * F (sigmaOf (spongePerm (h, k, k') π)) +
        flag (¬T.Inj (T.tab h)) := fun h ↦ by
    by_cases hi : T.Inj (T.tab h)
    · simp [hi]
    · simp only [hi, not_false_eq_true, flag_true, flag_false, zero_mul, zero_add]
      exact hF _
  calc avg (fun h : Z → X ↦ F (sigmaOf (spongePerm (h, k, k') π)))
      ≤ avg (fun h : Z → X ↦ flag (T.Inj (T.tab h)) * F (sigmaOf (spongePerm (h, k, k') π))) +
          avg (fun h : Z → X ↦ flag (¬T.Inj (T.tab h))) := by
        rw [← avg_add]
        exact avg_mono split
    _ = _ := by
        rw [T.avg_mask_fn (fun h ↦ F (sigmaOf (spongePerm (h, k, k') π))), T.avg_flag_not_tab]

end leanSphincs.QuantumGame.Qrpm.Paths
