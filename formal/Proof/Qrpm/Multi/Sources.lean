module

public import Proof.Qrpm.Multi.Single
public import Proof.Qrpm.Multi.Witnessed

@[expose] public section

/-!
# Hidden sources of the global cells, at multiplicity two: `κ = 2u`, `u = 2^-160`

The global structural layer is enabled exactly on `EnabledMasks` at the shared keys (`enabledₙ`); it
is the union of all users' frozen masks (`layerₙ`), covered by the absent sets `absentHₙ`,
`absentKₙ`, `absentK'ₙ` (`coversₙ`). The enabling flag depends only on the words, `π` and the
shared keys; resampling a hidden private source leaves it unchanged.

On register states whose every user projection is witnessed (`validₙ`), a missing cell of the
union is entered by a lone round of a constituent user (`witnessed_union_*`), whose one-block
label `(i, l)` has its source `srcₙ (i, l)` outside the shared record and in a fibre of relative
size `2^-160` (`carried`, `restrict_mem_fiberₙ`, `fiberₙ_rate`). The cell sources are
`Mass.cellSrc` with tags `{srcₙ l}`: a masked capacity names at most two labels
(`EnabledMasks.capLoad`), a block or a masked rate at most one, and the label weights are summed
even if two witnesses name the same hidden coordinate. This gives **`sourcesₙ`**: `Mass.Sources`
at `κ = 2 · 2^-160` for the global coordinates. No global capacity injectivity, no union over
users, no postselection on preparation, injective path cells or a good journal. `valid_of_safe`: a
globally guarded program (`Guardedₙ`, e.g. by `Lane.safe_liftR_guarded`) is supported on
`validₙ` at every observed query.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.StaticWave.Support
  _root_.leanSphincs.QuantumBridge _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open Qrom.Assembly.Chunks (shakeBytes_profile)
open scoped ENNReal Classical Kronecker

section fiber

variable [Params] {n : ℕ}

/-- The values of a global coordinate carrying the digest `a`: those of its local coordinate. -/
noncomputable def fiberₙ (a : Digest) (s : Coord n) : Finset (Field s) := Joint.fiber a (untag s)

/-- **Each global fibre weighs at most `2^-160`** of its coordinate. -/
theorem fiberₙ_rate (a : Digest) (s : Coord n) :
    ((fiberₙ a s).card : ℝ≥0∞) * (Fintype.card (Field s) : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
  Joint.fiber_rate a (untag s)

/-- User `i`'s local value is the global value at the tagged coordinate. -/
theorem restrict_heq (w : World n) (i : Fin n) (s : Paths.Joint.Coord) :
    HEq (restrict w i s) (w (tagAt i s)) := by
  rcases s with (r | x) | c <;> rfl

/-- A local value of user `i` in a fibre is the global value at the tagged coordinate. -/
theorem restrict_mem_fiberₙ (w : World n) (i : Fin n) (a : Digest) (s : Paths.Joint.Coord)
    (h : restrict w i s ∈ Joint.fiber a s) : w (tagAt i s) ∈ fiberₙ a (tagAt i s) := by
  have key {s s' : Paths.Joint.Coord} (e : s = s') {x : GraphSigner.Field Paths.Val s}
      {x' : GraphSigner.Field Paths.Val s'} (hx : HEq x x') (hm : x ∈ Joint.fiber a s) :
      x' ∈ Joint.fiber a s' := by
    subst e
    cases hx
    exact hm
  exact key (untag_tagAt i s).symm (restrict_heq w i s) h

variable (hsb : shakeBytes = 20480)

/-- The undisclosed source of a global label: user `i`'s local source, tagged. -/
noncomputable def srcₙ (l : Singleₙ n) : Coord n := tagAt l.1 (Joint.src hsb l.2)

/-- The source of a label is never a shared key coordinate. -/
theorem srcₙ_nonKey (l : Singleₙ n) (x : X ⊕ X) : srcₙ hsb l ≠ .inl (.inr x) := fun h ↦
  Joint.src_not_key hsb l.2 x (tagAt_injective l.1 (h.trans (tagAt_key l.1 x).symm))

end fiber

variable (π : Equiv.Perm (X × Z)) (p : Spec.Profile) {n : ℕ} (A : Fin n → Private.Word)

/-- The structural material of every user of a world. -/
noncomputable def matsAt (w : @World p.params n) : Fin n → @Paths.Mat p.params :=
  fun i ↦ Core.material p (A i) (@table p.params n w i)

/-- **The global structural layer** of a world: the union of every user's frozen masks. -/
noncomputable def allMasksₙ (w : @World p.params n) : Hw X Z :=
  letI := p.params
  unionMasks π (matsAt p A w) (ys w) (fs w)

/-- Each constituent of the global layer is the scalar frozen layer of its user's world. -/
theorem constituent_eq (w : @World p.params n) (i : Fin n) :
    @frozen p.params (matsAt p A w i) π (@ys p.params n w i) (@fs p.params n w) =
      Joint.allMasks π p (A i) (@restrict p.params n w i) := rfl

/-- **The joint enabling flag**: injective masked rates, global masked-capacity load at most two
and every user's scalar uniqueness over all labels of all users. It depends only on the words,
`π` and the shared keys. -/
def enabledₙ (w : @World p.params n) : Prop :=
  letI := p.params
  EnabledMasks (paramₙ p A) π (fs w)

/-- The extra layer: the full structural union when enabled, empty otherwise. -/
noncomputable def layerₙ (w : @World p.params n) : Hw X Z :=
  if enabledₙ π p A w then allMasksₙ π p A w else hwEmpty X Z

def absentHₙ (w : @World p.params n) : Set Z :=
  {z | enabledₙ π p A w ∧ (allMasksₙ π p A w).1 z ≠ none}

def absentKₙ (w : @World p.params n) : Set X :=
  {x | enabledₙ π p A w ∧ (allMasksₙ π p A w).2.1 x ≠ none}

def absentK'ₙ (w : @World p.params n) : Set X :=
  {x | enabledₙ π p A w ∧ (allMasksₙ π p A w).2.2 x ≠ none}

theorem coversₙ (w : @World p.params n) : Covers (layerₙ π p A w) (absentHₙ π p A w)
    (absentKₙ π p A w) (absentK'ₙ π p A w) := by
  unfold layerₙ
  split
  · rename_i he
    exact ⟨fun _ h ↦ ⟨he, h⟩, fun _ h ↦ ⟨he, h⟩, fun _ h ↦ ⟨he, h⟩⟩
  · exact ⟨fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩

/-- **Resampling a hidden source keeps the enabling flag**: it reads only the shared keys. -/
theorem enabledₙ_update :
    letI := p.params
    ∀ (w : World n) (l : Singleₙ n) (x : Field (srcₙ (shakeBytes_profile p) l)),
      enabledₙ π p A (Function.update w (srcₙ (shakeBytes_profile p) l) x) ↔ enabledₙ π p A w := by
  let _ := p.params
  intro w l x
  unfold enabledₙ
  rw [fs_update w (srcₙ_nonKey (shakeBytes_profile p) l) x]

/-- Every user projection of the shared record is witnessed for its frozen masks. -/
def validₙ {M : Type} (w : @World p.params n)
    (a : HwReg X Z (Finset (@Coord p.params n) × M)) : Prop :=
  letI := p.params
  Witnessedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p) (Support.proj a)

/-- **Supported on valid registers**: a realized global program that is globally guarded from the
empty hardwire presents every observed query only on register states whose every user projection
is witnessed, the invariant of `sourcesₙ`. -/
theorem valid_of_safe {M : Type} [Fintype M] [DecidableEq M]
    (m₀ : Finset (@Coord p.params n) × M) (w : @World p.params n) {Ω : QReg → Type} {B : QReg}
    {x : Tree X Z (@Coord p.params n) M Ω B} {Q : Book X Z (@Coord p.params n) → Prop}
    (hx : letI := p.params
      Safe (Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p)) Q x
        (hwEmpty X Z, m₀.1))
    (σ : Matrix B B ℂ) :
    (runtimeR m₀).ForallQueries .instruments
      (Mass.invSupp (runtimeR m₀) Support.observe (validₙ π p A w)) x
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  let _ := p.params
  refine (Support.safe_initial m₀ hx Support.observe (fun _ h ↦ h) σ).mono _
    fun i E ρ h hi a hn ↦ h hi a fun hg ↦ hn (Guardedₙ.witnessed hg)

/-- **Hidden sources of weight `2 · 2^-160` per global cell**, for all users at once: the
`h`-cell sum is at most `2u` by capacity load two, the `k`- and `k'`-cell sums at most `u` by
injectivity. -/
noncomputable def sourcesₙ (M : Type) :
    letI := p.params
    Mass.Sources X Z (Coord n) M (Coord n) Field (fun a ↦ a.2.2.1)
      (validₙ π p A) (absentHₙ π p A) (absentKₙ π p A) (absentK'ₙ π p A)
      (2 * (2 ^ 160 : ℝ≥0∞)⁻¹) := by
  let _ := p.params
  let cells := masksₙ (paramₙ p A) π
  let src := srcₙ (n := n) (shakeBytes_profile p)
  let tags : Singleₙ n → Finset (Coord n) := fun l ↦ {src l}
  let bad : Singleₙ n → (s : Coord n) → Finset (Field s) := fun l ↦ fiberₙ l.2.2
  let good : JointKey → Prop := EnabledMasks (paramₙ p A) π
  have hu : ∀ (l : Singleₙ n) (s : Coord n) (w : World n) (x : Field s), s ∈ tags l →
      fs (Function.update w s x) = fs w := by
    intro l s w x hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact fs_update w (srcₙ_nonKey _ l) x
  have hb : ∀ l, ∑ s ∈ tags l, ((bad l s).card : ℝ≥0∞) * (Fintype.card (Field s) : ℝ≥0∞)⁻¹ ≤
      (2 ^ 160 : ℝ≥0∞)⁻¹ := fun l ↦ by
    rw [Finset.sum_singleton]
    exact fiberₙ_rate _ _
  have hmem {w : World n} (hg : good (fs w)) {l : Singleₙ n} {C : Type} [DecidableEq C]
      (c : JointKey → Singleₙ n → C) (hw : w (src l) ∈ bad l (src l)) :
      w (src l) ∈ Mass.cellSrc tags bad good fs c (c (fs w) l) (src l) w :=
    Mass.mem_cellSrc tags bad good fs c hg rfl (Finset.mem_singleton_self _) hw
  have hone : ∀ {C : Type} [DecidableEq C] (c : JointKey → Singleₙ n → C),
      (∀ g, good g → Function.Injective (c g)) → ∀ (y : C) (w : World n),
      ∑ s, ((Mass.cellSrc tags bad good fs c y s w).card : ℝ≥0∞) *
        (Fintype.card (Field s) : ℝ≥0∞)⁻¹ ≤ 2 * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
    intro C _ c hc y w
    refine (Mass.sum_cellSrc_le tags bad good fs c 1
      (fun g hg ↦ Mass.card_filter_le_one_of_injective (hc g hg)) _ hb y w).trans ?_
    gcongr
    norm_num
  have hcar (w : World n) (a : HwReg X Z (Finset (Coord n) × M)) (i : Fin n) (r : Paths.Round)
      (hl : Joint.Lone (shakeBytes_profile p) (projBook i (Support.proj a)) r) :
      ∃ l : Joint.Single, xp (matsAt p A w i) (ys w i) r = Joint.block (paramₙ p A i) l ∧
        srcₙ (shakeBytes_profile p) (i, l) ∉ a.2.2.1 ∧
        w (srcₙ (shakeBytes_profile p) (i, l)) ∈
          fiberₙ l.2 (srcₙ (shakeBytes_profile p) (i, l)) := by
    obtain ⟨l, hx, hu, hb⟩ := Joint.carried p (A i) (restrict w i) _ r hl
    exact ⟨l, hx, fun h ↦ hu (mem_projBook.mpr h), restrict_mem_fiberₙ w i l.2 _ hb⟩
  have hz : ∀ w z (a : HwReg X Z (Finset (Coord n) × M)), validₙ π p A w a →
      z ∈ absentHₙ π p A w → a.2.1.1 z = none → good (fs w) ∧
        ∃ l, cells.capZ (fs w) l = z ∧ src l ∉ a.2.2.1 ∧ w (src l) ∈ bad l (src l) := by
    intro w z a h hz hn
    obtain ⟨i, r, he, hl⟩ := witnessed_union_h h hz.2 hn
    obtain ⟨l, hh, hu, hb⟩ := hcar w a i r hl
    refine ⟨hz.1, (i, l), ?_, hu, hb⟩
    rw [Joint.first_cap _ _ _ _ _ hl.1, hh] at he
    exact he
  have hx : ∀ w x (a : HwReg X Z (Finset (Coord n) × M)), validₙ π p A w a →
      x ∈ absentKₙ π p A w → a.2.1.2.1 x = none → good (fs w) ∧
        ∃ l, cells.blkX (fs w) l = x ∧ src l ∉ a.2.2.1 ∧ w (src l) ∈ bad l (src l) := by
    intro w x a h hx hn
    obtain ⟨i, r, he, hl⟩ := witnessed_union_k h hx.2 hn
    obtain ⟨l, hh, hu, hb⟩ := hcar w a i r hl
    exact ⟨hx.1, (i, l), hh.symm.trans he, hu, hb⟩
  have hx' : ∀ w x (a : HwReg X Z (Finset (Coord n) × M)), validₙ π p A w a →
      x ∈ absentK'ₙ π p A w → a.2.1.2.2 x = none → good (fs w) ∧
        ∃ l, cells.rateX (fs w) l = x ∧ src l ∉ a.2.2.1 ∧ w (src l) ∈ bad l (src l) := by
    intro w x a h hx hn
    obtain ⟨i, r, he, hl⟩ := witnessed_union_k' h hx.2 hn
    obtain ⟨l, hh, hu, hb⟩ := hcar w a i r hl
    refine ⟨hx.1, (i, l), ?_, hu, hb⟩
    rw [Joint.first_mid _ _ _ _ _ hl.1, hh] at he
    exact he
  refine { sh := fun _ _ ↦ Finset.univ, sk := fun _ _ ↦ Finset.univ, sk' := fun _ _ ↦ Finset.univ
           Fh := fun z _ ↦ Mass.cellSrc tags bad good fs cells.capZ z
           Fk := fun x _ ↦ Mass.cellSrc tags bad good fs cells.blkX x
           Fk' := fun x _ ↦ Mass.cellSrc tags bad good fs cells.rateX x
           hFh := fun z _ ↦ Mass.cellSrc_update tags bad good fs cells.capZ hu z
           hFk := fun x _ ↦ Mass.cellSrc_update tags bad good fs cells.blkX hu x
           hFk' := fun x _ ↦ Mass.cellSrc_update tags bad good fs cells.rateX hu x
           hh := fun w z a h hc hn ↦ ?_, hk := fun w x a h hc hn ↦ ?_
           hk' := fun w x a h hc hn ↦ ?_
           hκh := fun z _ w ↦ ?_
           hκk := fun x _ w ↦ hone cells.blkX (fun _ hg ↦ hg.blk_injective) x w
           hκk' := fun x _ w ↦ hone cells.rateX (fun _ hg ↦ hg.rate_injective) x w }
  · obtain ⟨hg, l, rfl, ha, hm⟩ := hz w z a h hc hn
    exact ⟨_, Finset.mem_univ _, ha, hmem hg cells.capZ hm⟩
  · obtain ⟨hg, l, rfl, ha, hm⟩ := hx w x a h hc hn
    exact ⟨_, Finset.mem_univ _, ha, hmem hg cells.blkX hm⟩
  · obtain ⟨hg, l, rfl, ha, hm⟩ := hx' w x a h hc hn
    exact ⟨_, Finset.mem_univ _, ha, hmem hg cells.rateX hm⟩
  · refine (Mass.sum_cellSrc_le tags bad good fs cells.capZ 2 (fun _ hg ↦ hg.capLoad) _ hb z
      w).trans_eq ?_
    rw [Nat.cast_ofNat]

end leanSphincs.QuantumGame.Multi.Qrpm
