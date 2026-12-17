module

public import Proof.Qrpm.Multi.Judge
public import Proof.Qrpm.Multi.Hit
public import Proof.Qrpm.Multi.ShortEvent
public import Proof.Qrpm.Multi.Saved
public import Proof.Qrpm.Multi.PreparedHardware
public import Proof.Qrpm.Multi.Sources

@[expose] public section

/-!
# The selected user's verdict lands in the joint short event

The judge of the joint machine (`judgeₙ`) verifies the forgery of **one** selected user `i`
against `i`'s key. Its accepting log is held by the global register `s = (D, W, m)`: one shared
hardware `W` (installed rows of all users, `SafeJ`) over the live databases `D`. At a basis witness
only the classical facts of `i` are projected (`hwOn`, `hwOff`): the rows of `W` at `i`'s frozen
cells stay hardware, every other installed row is moved into the databases. The union read by the
judge is unchanged (`hwView_split`), the projection is `i`'s scalar safe register
(`safeW_hwOn`), and outside the **global** contact `contactₙ` the projection has no scalar
contact (`noContact_hwOn`). The static trial rows are those of the **global** registry `gStatic`
of all users (`Sub` of the decompressed witness by the global sector), the frozen register is the
global start register `startₙ = fullJ` over `gStatic`.

The scalar classification is rerun at the hit construction (`Hit.judge_hit_own`), with the owned
targets `strAt … i` and the coverage tails `covAt … i` of `i` only. Its shadow hit on the projected
databases is a shadow hit on the global databases (`union_startₙ_hwOff`), hence in the joint event
(`mem_shadow7ₙ_of_hit`). Only one user is selected; there is no union over possible targets.

* `contactₙ`, `noContact_fullJ`: the global contact (live cells at absent addresses of the
  global structural layer); outside it, no live cell sits at a row of the shared frozen forest.
* `startₙ`, `leafIₙ`: the global start register and the decompressed invariant (global hardware,
  global trial sector, saved calls).
* `leaf_heldₙ`: the judge is held for `LeafGoodD (bookBad7ₙ … j (seen) ∪ contactₙ) SafeJ leafIₙ
  Won 920 920 920`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  Concrete SignatureWitness
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Paths
  leanSphincs.QuantumGame.Qrpm.GraphTarget leanSphincs.QuantumGame.Qrpm.GraphLabels
  leanSphincs.QuantumGame.Qrpm.GraphSurrogate leanSphincs.QuantumGame.Qrpm.Shadow
  leanSphincs.QuantumGame.Qrpm.Core leanSphincs.QuantumGame.Qrpm.MixedTarget
  leanSphincs.QuantumGame.Qrpm.FixedTrial leanSphincs.QuantumGame.Qrpm.JudgeCases
  Qrom.Assembly.Commit leanSphincs.Quantum.Selection
  leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning Pages
open Qrom.Assembly.JudgeLeaf (LeafGoodD)
open leanSphincs.QuantumGame.Qrpm.Judge (Held)
open _root_.Quantum.Xmss.Assembly (recSpec ProgOf)
open OracleSpec Spec

/-! ## Projecting a register to the cells of one frozen register -/

section proj

variable {α β : Type}

/-- The cells of `w` where `f` is present. -/
def onC (f w : α → Option β) : α → Option β := fun a ↦ if (f a).isSome then w a else none

/-- The cells of `w` where `f` is absent. -/
def offC (f w : α → Option β) : α → Option β := fun a ↦ if (f a).isSome then none else w a

theorem or_onC_offC (f w d : α → Option β) (a : α) :
    (w a).or (d a) = (onC f w a).or ((offC f w a).or (d a)) := by
  unfold onC offC
  split <;> simp

theorem onC_sub {f g w : α → Option β} (hw : ∀ a v, w a = some v → g a = some v)
    (hf : ∀ a v, f a = some v → g a = some v) : ∀ a v, onC f w a = some v → f a = some v := by
  intro a v h
  unfold onC at h
  split at h
  · rename_i hs
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
    rw [hu, ← Option.some_inj.1 ((hf a u hu).symm.trans (hw a v h))]
  · cases h

theorem onC_noContact {f g w d : α → Option β} (hf : ∀ a, f a ≠ none → g a ≠ none)
    (hc : ∀ a, w a = none → g a ≠ none → d a = none) :
    ∀ a, onC f w a = none → f a ≠ none → ((offC f w a).or (d a)) = none := by
  intro a hw hn
  have hs : (f a).isSome := Option.isSome_iff_ne_none.2 hn
  unfold onC at hw
  unfold offC
  simp only [hs, ↓reduceIte, Option.none_or] at hw ⊢
  exact hc a hw (hf a hn)

theorem onC_ne_none {f w : α → Option β} {a : α} (h : onC f w a ≠ none) : w a ≠ none := by
  unfold onC at h
  split at h
  · exact h
  · exact absurd rfl h

theorem onC_of_some {f w : α → Option β} {a : α} {u v : β} (hf : f a = some u)
    (hw : w a = some v) : onC f w a = some v := by
  unfold onC
  rw [hf]
  exact hw

/-- **Moving the off rows into the databases leaves the view.** Off the frozen register `F`
and the static rows `S`, the projected databases add nothing an absent `F` cell could see. -/
theorem or_offC_eq {fi fJ s w d : Option β} (hfi : ∀ u, fi = some u → fJ = some u)
    (hw : ∀ u, w = some u → fJ = some u) :
    (fJ.or s).or ((if fi.isSome then none else w).or d) = (fJ.or s).or d := by
  cases hfJ : fJ with
  | some u => rfl
  | none =>
    cases s with
    | some v => rfl
    | none =>
      cases hfi' : fi with
      | some u => exact absurd (hfi u hfi') (by rw [hfJ]; simp)
      | none =>
        cases hw' : w with
        | some u => exact absurd (hw u hw') (by rw [hfJ]; simp)
        | none => rfl

/-- **One cell of the shadow extension**: the frozen register of one user inside the shared one,
the static rows off it, the off rows of `W` inside it, and no contact. -/
theorem or_extends {fi fJ s w d : Option β} (hfi : ∀ u, fi = some u → fJ = some u)
    (hoff : s ≠ none → fJ = none) (hw : ∀ u, w = some u → fJ = some u)
    (hc : w = none → fJ ≠ none → d = none) {v : β}
    (h : fi.or (s.or ((if fi.isSome then none else w).or d)) = some v) :
    fJ.or (s.or ((if fi.isSome then none else w).or d)) = some v := by
  cases hfi' : fi with
  | some u =>
    rw [hfi'] at h
    rw [hfi u hfi']
    exact h
  | none =>
    rw [hfi'] at h
    simp only [Option.none_or, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hfJ : fJ with
    | none => exact h
    | some u =>
      have hs : s = none := by
        by_contra hs
        rw [hoff hs] at hfJ
        cases hfJ
      rw [hs, Option.none_or] at h ⊢
      cases hw' : w with
      | some u' =>
        have e : u = u' := Option.some_inj.1 (hfJ.symm.trans (hw u' hw'))
        rw [hw', Option.some_or] at h
        rw [Option.some_or, e]
        exact h
      | none =>
        rw [hw', Option.none_or, hc hw' (by rw [hfJ]; simp)] at h
        cases h

variable {X Z : Type}

/-- The rows of `W` at the cells of `F`. -/
def hwOn (F W : Hw X Z) : Hw X Z := (onC F.1 W.1, onC F.2.1 W.2.1, onC F.2.2 W.2.2)

/-- The rows of `W` off the cells of `F`. -/
def hwOff (F W : Hw X Z) : Hw X Z := (offC F.1 W.1, offC F.2.1 W.2.1, offC F.2.2 W.2.2)

/-- **The view is unchanged** by moving the rows off `F` into the databases. -/
theorem hwView_split (F W : Hw X Z) (D : DbReg X Z) :
    hwView W D = hwView (hwOn F W) (hwView (hwOff F W) D) :=
  Prod.ext (funext fun z ↦ or_onC_offC _ _ _ z) <|
    Prod.ext (funext fun x ↦ or_onC_offC _ _ _ x) (funext fun x ↦ or_onC_offC _ _ _ x)

theorem sub_hwOn {F G W : Hw X Z} (hW : Sub W G) (hF : Sub F G) : Sub (hwOn F W) F :=
  ⟨onC_sub hW.1 hF.1, onC_sub hW.2.1 hF.2.1, onC_sub hW.2.2 hF.2.2⟩

/-- **No contact of the projection** from no contact of the shared register `G ⊇ F`. -/
theorem noContact_hwOn {F G W D : Hw X Z} (hF : (∀ z, F.1 z ≠ none → G.1 z ≠ none) ∧
      (∀ x, F.2.1 x ≠ none → G.2.1 x ≠ none) ∧ ∀ x, F.2.2 x ≠ none → G.2.2 x ≠ none)
    (hc : NoContact G W D) : NoContact F (hwOn F W) (hwView (hwOff F W) D) :=
  ⟨onC_noContact hF.1 hc.1, onC_noContact hF.2.1 hc.2.1, onC_noContact hF.2.2 hc.2.2⟩

theorem progOf_hwOn {F W : Hw X Z} {c : HwProg X Z} (hF : ProgOf F c) (hW : ProgOf W c) :
    ProgOf (hwOn F W) c := by
  cases c with
  | programH z v => exact onC_of_some (f := F.1) hF hW
  | programK x v => exact onC_of_some (f := F.2.1) hF hW
  | programK' x v => exact onC_of_some (f := F.2.2) hF hW

/-- Presence in a register inside another. -/
theorem present_of_sub {F G : Hw X Z} (h : Sub F G) :
    (∀ z, F.1 z ≠ none → G.1 z ≠ none) ∧ (∀ x, F.2.1 x ≠ none → G.2.1 x ≠ none) ∧
      ∀ x, F.2.2 x ≠ none → G.2.2 x ≠ none := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hz
    rw [h.1 z v hv]
    exact Option.some_ne_none v
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
    rw [h.2.1 x v hv]
    exact Option.some_ne_none v
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
    rw [h.2.2 x v hv]
    exact Option.some_ne_none v

end proj

/-! ## The global contact and the global start register -/

section global

variable (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ} (A : Fin n → Private.Word)
  (w : @World p.params n) (t : SpongeKeys X Z)

/-- **The global contact**: a live cell at an absent address of the global structural layer,
not yet installed. -/
def contactₙ {N : Type} : Set (HwReg X Z N) :=
  ShadowContact.Contact (absentHₙ π p A w) (absentKₙ π p A w) (absentK'ₙ π p A w)

/-- The shared frozen forest of the world `w`. -/
noncomputable abbrev fullₙ : Hw X Z :=
  fullJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w)

/-- **The global start register**: the shared frozen forest over the static rows of every user's
trials. -/
noncomputable def startₙ : Hw X Z :=
  letI := p.params
  hwView (fullₙ π p A w) (gStatic (mats p A (@table p.params n w)) (ys w) π t)

variable {π p A w t}

/-- A present row of the shared forest is present in the global structural layer. -/
theorem fullJ_present :
    (∀ z, (fullₙ π p A w).1 z ≠ none → (allMasksₙ π p A w).1 z ≠ none) ∧
      (∀ x, (fullₙ π p A w).2.1 x ≠ none → (allMasksₙ π p A w).2.1 x ≠ none) ∧
      ∀ x, (fullₙ π p A w).2.2 x ≠ none → (allMasksₙ π p A w).2.2 x ≠ none := by
  let _ := p.params
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hz
    obtain ⟨⟨i, r⟩, rfl, -⟩ := fullJ_h_witness hv
    refine joinDb_ne_none.2 ⟨i, Option.isSome_iff_ne_none.1 ?_⟩
    exact (GraphRuntime.Staged.Joint.frozen_h_isSome _ π _ _ _).2 ⟨r, rfl⟩
  · by_contra hn
    refine hx (ite_eq_right ?_)
    rintro ⟨i, hi⟩
    exact (joinDb_ne_none.2 ⟨i, Option.isSome_iff_ne_none.1 hi⟩) hn
  · by_contra hn
    refine hx (ite_eq_right ?_)
    rintro ⟨i, hi⟩
    exact (joinDb_ne_none.2 ⟨i, Option.isSome_iff_ne_none.1 hi⟩) hn

/-- **Outside the global contact**, on an enabled world, no live cell sits at a row of the shared
frozen forest that the hardware lacks. -/
theorem noContact_fullJ {N : Type} (he : enabledₙ π p A w) {s : HwReg X Z N}
    (hs : s ∉ contactₙ π p A w) : NoContact (fullₙ π p A w) s.2.1 s.1 := by
  have hc : NoContact (allMasksₙ π p A w) s.2.1 s.1 := by
    refine ShadowContact.noContact_of_not_mem_contact ?_ hs
    exact ⟨fun _ h ↦ ⟨he, h⟩,
      fun _ h ↦ ⟨he, h⟩,
      fun _ h ↦ ⟨he, h⟩⟩
  obtain ⟨h1, h2, h3⟩ := fullJ_present (π := π) (p := p) (A := A) (w := w)
  exact ⟨fun z hw hF ↦ hc.1 z hw (h1 z hF), fun x hw hF ↦ hc.2.1 x hw (h2 x hF),
    fun x hw hF ↦ hc.2.2 x hw (h3 x hF)⟩

end global

/-! ## The projection of a safe shared register -/

section safe

variable {π : Equiv.Perm (X × Z)} {p : Profile} {n : ℕ} {A : Fin n → Private.Word}
  {T : Fin n → Private.Table} {y : Fin n → @Round p.params → X} {f : JointKey}

/-- **The projection of a safe shared register to user `i`'s frozen cells is `i`'s scalar safe
register.** -/
theorem safeW_hwOn (hi : Function.Injective (capJ π p A T y f)) (i : Fin n)
    {bs : Fin n → List (@StaticWave.GraphSigner.Batch p.params)} {W : Hw X Z} (h : SafeJ π p A T y f bs W) :
    Deploy.SafeW π p (A i) (T i) (y i) f (bs i) (hwOn (Deploy.full π p (A i) (T i) (y i) f) W) := by
  let _ := p.params
  refine ⟨sub_hwOn h.1 (full_within hi i), fun g hg c hc ↦ ?_, fun r hr ↦ h.2.2 (i, r) ?_⟩
  · exact progOf_hwOn (Deploy.batchProgs_frozen π _ _ f (capAt_injective hi i) g c hc) (h.2.1 i g hg c hc)
  · exact onC_ne_none hr

end safe

/-! ## The terminal leaf of the joint journal -/

section leaf

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Private.Word) (w : @World p.params n) (t : SpongeKeys X Z)

/-- **The decompressed invariant of the joint leaf**: the shared hardware is safe for every
user's installed batches, the global trial sector holds, and the saved calls are held. -/
def leafIₙ (j : Fin n → @StaticWave.Journal p.params) (L : List Trial.Call)
    (s : @Storeₙ p.params M n) : Prop :=
  letI := p.params
  SafeJ π p A (@table p.params n w) (ys w) (fs w) (batchesJ j) s.2.1 ∧
    StaticWave.Triple.SecEvent3 (gReg (mats p A (@table p.params n w)) (ys w) π t) t s.1 ∧
    s ∈ Trial.PageD π L

variable {π p A w t}

/-- **The projected databases add nothing to the global start register.** -/
theorem union_startₙ_hwOff {Fi W : Hw X Z} {D : DbReg X Z}
    (hFi : Sub Fi (fullₙ π p A w)) (hW : Sub W (fullₙ π p A w)) :
    union (startₙ π p A w t) (hwView (hwOff Fi W) D) = union (startₙ π p A w t) D := by
  unfold union
  congr 1
  refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
  · exact or_offC_eq (hFi.1 z) (hW.1 z)
  · exact or_offC_eq (hFi.2.1 x) (hW.2.1 x)
  · exact or_offC_eq (hFi.2.2 x) (hW.2.2 x)

/-- **The shadow extension of the projection**: the global start register over the projected
databases extends user `i`'s frozen register over the global static rows over the same
databases. -/
theorem extendsAll_startₙ {Fi W : Hw X Z} {D : DbReg X Z}
    (hFi : Sub Fi (fullₙ π p A w)) (hW : Sub W (fullₙ π p A w))
    (hoff : letI := p.params
      DeployTrial.OffW (gReg (mats p A (@table p.params n w)) (ys w) π t) (fullₙ π p A w))
    (hc : NoContact (fullₙ π p A w) W D) :
    letI := p.params
    ExtendsAll (union (startₙ π p A w t) (hwView (hwOff Fi W) D))
      (union Fi (hwView (gStatic (mats p A (table w)) (ys w) π t) (hwView (hwOff Fi W) D))) := by
  let _ := p.params
  unfold startₙ
  rw [union_hwView_assoc]
  refine ⟨⟨fun x a h ↦ ?_, fun x a h ↦ ?_⟩, fun z v h ↦ ?_⟩
  · refine or_extends (hFi.2.1 x) (fun hs ↦ hoff.2.1 x ?_) (hW.2.1 x) (hc.2.1 x) h
    by_contra hm
    exact hs (ite_eq_right hm)
  · refine or_extends (hFi.2.2 x) (fun hs ↦ hoff.2.2 x ?_) (hW.2.2 x) (hc.2.2 x) h
    by_contra hm
    exact hs (ite_eq_right hm)
  · refine or_extends (hFi.1 z) (fun hs ↦ hoff.1 z ?_) (hW.1 z) (hc.1 z) h
    by_contra hm
    exact hs (ite_eq_right hm)

/-- **No contact of the projection with the global static rows over its databases.** -/
theorem noContact_gStatic {Fi W : Hw X Z} {D : DbReg X Z} (hFi : Sub Fi (fullₙ π p A w))
    (hoff : letI := p.params
      DeployTrial.OffW (gReg (mats p A (@table p.params n w)) (ys w) π t) (fullₙ π p A w))
    (hc : NoContact Fi (hwOn Fi W) (hwView (hwOff Fi W) D)) :
    letI := p.params
    NoContact Fi (hwOn Fi W)
      (hwView (gStatic (mats p A (table w)) (ys w) π t) (hwView (hwOff Fi W) D)) := by
  let _ := p.params
  obtain ⟨p1, p2, p3⟩ := present_of_sub hFi
  refine ⟨fun z hw hF ↦ ?_, fun x hw hF ↦ ?_, fun x hw hF ↦ ?_⟩
  · have hs : (gStatic (mats p A (table w)) (ys w) π t).1 z = none :=
      ite_eq_right fun hm ↦ p1 z hF (hoff.1 z hm)
    simp only [hwView, hs, Option.none_or]
    exact hc.1 z hw hF
  · have hs : (gStatic (mats p A (table w)) (ys w) π t).2.1 x = none :=
      ite_eq_right fun hm ↦ p2 x hF (hoff.2.1 x hm)
    simp only [hwView, hs, Option.none_or]
    exact hc.2.1 x hw hF
  · have hs : (gStatic (mats p A (table w)) (ys w) π t).2.2 x = none :=
      ite_eq_right fun hm ↦ p3 x hF (hoff.2.2 x hm)
    simp only [hwView, hs, Option.none_or]
    exact hc.2.2 x hw hF

/-- A cell off `W` keeps the database value under the projection. -/
theorem offC_or_of_none {α β : Type} {f w d : α → Option β} {a : α} (hw : w a = none) :
    (offC f w a).or (d a) = d a := by
  unfold offC
  split <;> simp [hw]

/-- **The global trial sector survives the projection** of a register off the registry. -/
theorem secEvent3_hwOff {B : StaticWave.Triple.Registry X Z} {Fi W : Hw X Z} {D : DbReg X Z}
    (hW : DeployTrial.OffW B W) (h : StaticWave.Triple.SecEvent3 B t D) :
    StaticWave.Triple.SecEvent3 B t (hwView (hwOff Fi W) D) :=
  ⟨fun z hz ↦ (offC_or_of_none (hW.1 z hz)).trans (h.1 z hz),
    fun x hx ↦ (offC_or_of_none (hW.2.1 x hx)).trans (h.2.1 x hx),
    fun x hx ↦ (offC_or_of_none (hW.2.2 x hx)).trans (h.2.2 x hx)⟩

/-- **The saved calls survive the projection** of a register off their cells. -/
theorem fixD_hwOff {L : List Trial.Call} {Fi W : Hw X Z} {D : DbReg X Z}
    (hW : DeployTrial.OffW (Trial.pageReg π L) W) (h : ∀ c ∈ L, Trial.FixD π c D) :
    ∀ c ∈ L, Trial.FixD π c (hwView (hwOff Fi W) D) := by
  intro c hc
  obtain ⟨f1, f2, f3⟩ := h c hc
  refine ⟨(offC_or_of_none (hW.2.1 _ ?_)).trans f1, (offC_or_of_none (hW.2.2 _ ?_)).trans f2,
    (offC_or_of_none (hW.1 _ ?_)).trans f3⟩
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c : Trial.Call ↦ c.1.1) hc)
  · exact List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := fun c : Trial.Call ↦ (Trial.wq π c.1 c.2).1) hc)
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c : Trial.Call ↦ Trial.cq π c.1 c.2) hc)

/-- The global static rows are held by a register of the global sector. -/
theorem sub_gStatic {D : DbReg X Z}
    (h : letI := p.params
      StaticWave.Triple.SecEvent3 (gReg (mats p A (@table p.params n w)) (ys w) π t) t D) :
    letI := p.params
    Sub (gStatic (mats p A (table w)) (ys w) π t) D := by
  let _ := p.params
  refine ⟨fun z v hz ↦ ?_, fun x v hx ↦ ?_, fun x v hx ↦ ?_⟩
  · simp only [gStatic] at hz
    split_ifs at hz with hm
    cases hz
    exact h.1 z hm
  · simp only [gStatic] at hx
    split_ifs at hx with hm
    cases hx
    exact h.2.1 x hm
  · simp only [gStatic] at hx
    split_ifs at hx with hm
    cases hx
    exact h.2.2 x hm

variable (π p A w t)

open scoped Classical in
/-- **The terminal leaf of the joint journal is held** in the joint short event of the journals'
disclosures at the forged user alone, at the global start register, or the global
contact: on a jointly usable world (every user prepared, the joint forest separated) with the
global structural layer enabled and no surrogate coordinate hit of any user, for journals fitting
the tagged log and memo slice by slice and saved with the one global list of calls `L`. -/
theorem leaf_heldₙ (hU : UsableAll π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) t)
    (he : enabledₙ π p A w)
    (hSur : ∀ i, letI := p.params
      ¬SurrogateHit (material p (A i) (table w i))
        (Qrom.Graph.surT (StaticWave.Wots.shakeTable (A i) (table w i)) StaticWave.Wots.privSeed)
        (ys w i))
    {j : Fin n → @StaticWave.Journal p.params} {mo : Keyed.Memo (Keyed.Key n)}
    {L : List Trial.Call} (o : Multi.Output n)
    (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hd : d o.1.1 = (@Shared.seenₙ p.params n j) o.1.1)
    (hfit : FitsJ π p A (@table p.params n w) (@ys p.params n w) t j o.2 mo)
    (hsaved : SavedJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) j L) :
    letI := p.params
    Held (T := recSpec (@Coord p.params n) (Fin n → M))
      (LeafGoodD (bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A
          (@table p.params n w) (@ys p.params n w) (startₙ π p A w t) t j d ∪
          contactₙ π p A w)
        (fun Wm ↦ SafeJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) (batchesJ j) Wm.1)
        (leafIₙ (M := M) π p A w t j L) Shared.Won 920 920 920)
      (judgeₙ (M := M) π p A w o) [] := by
  let _ : Params := p.params
  set i := o.1.1 with hi_def
  let _ : ShakeTable := ⟨StaticWave.Wots.shakeTable (A i) (table w i)⟩
  have hi := hU.capJ_injective
  have hoff := hU.offW_fullJ
  have hP := hU.user i
  refine judgeₙ_heldD π p A w o _ _ _ fun L' ⟨s₀, hI, _, hag₀⟩ hrun hfresh s hInv hag ↦ ?_
  by_cases hcon : s ∈ contactₙ π p A w
  · exact .inr hcon
  refine .inl ?_
  obtain ⟨h, k, k'⟩ := t
  have hf := hP.cap
  have hok := hP.ok
  -- the projection to the selected user's frozen cells
  set Fi := Deploy.full π p (A i) (table w i) (ys w i) (fs w) with hFi_def
  have hFJ : Sub Fi (fullₙ π p A w) := full_within hi i
  have hsafe := safeW_hwOn hi i hInv
  have hsafe₀ := safeW_hwOn hi i hI.1
  have hcJ := noContact_fullJ he hcon
  have hc : NoContact Fi (hwOn Fi s.2.1) (hwView (hwOff Fi s.2.1) s.1) :=
    noContact_hwOn (present_of_sub hFJ) hcJ
  have hoff₀ := hI.1.offW hoff
  have hsec := secEvent3_hwOff (Fi := Fi) hoff₀ hI.2.1
  have hGs := sub_gStatic hsec
  have hD : Sub (SkeletonMixed.static (material p (A i) (table w i)) (ys w i) π k k' h)
      (hwView (hwOff Fi s₀.2.1) s₀.1) :=
    sub_static_of_sec (p := p) (P := A i) (T := table w i) (y := ys w i) (t := (h, k, k'))
      ⟨fun z hz ↦ hsec.1 z ((reg_le_gReg p A (table w) (ys w) π (h, k, k') i).1 hz),
        fun x hx ↦ hsec.2.1 x ((reg_le_gReg p A (table w) (ys w) π (h, k, k') i).2.1 hx),
        fun x hx ↦ hsec.2.2 x ((reg_le_gReg p A (table w) (ys w) π (h, k, k') i).2.2 hx)⟩
  have hpg := fixD_hwOff (Fi := Fi) (hI.1.offW hsaved.off) hI.2.2
  have hsaved_i := hsaved.local hi i
  have hfit_i := hfit.local i
  have hrep := Book.Saved.reports π p (A i) (table w i) (ys w i) (fs w) hsaved_i hpg
  let R : Private.Bases := fun m ↦ (Shared.memoAt mo i m).getD (Stopped.zeroBases m)
  have hR : ∀ m u, Shared.memoAt mo i m = some u → R m = u := fun m u hm ↦ by simp [R, hm]
  have hlog := Book.logFits hf hD hok hfit_i hrep hR
  set o' : QuantumGame.Output := (o.1.2, (localLog i o.2).filter fun e ↦ e.2.isSome) with ho'
  have hfresh' : fresh o' := fun hm ↦ hfresh (List.mem_filter.1 hm).1
  obtain ⟨hpar, hroot⟩ := Book.pk_spec hf (D₀ := hwView (hwOff Fi s₀.2.1) s₀.1) R
  have hss : SameSigned (Book.trB p ((localLog i o.2).filter fun e ↦ e.2.isSome))
      (Book.trB p (localLog i o.2)) :=
    sameSigned_filter (localLog i o.2) _ fun e ↦ by cases e.2 <;> rfl
  have hdom : Event.DominatedBy (disclosed
      (Book.keyF π (Book.total π p (A i) (table w i) (ys w i) (fs w)
        (hwView (hwOff Fi s₀.2.1) s₀.1)) R)
      (Book.pkF π p (A i) (table w i) (Book.total π p (A i) (table w i) (ys w i) (fs w)
        (hwView (hwOff Fi s₀.2.1) s₀.1)) R)
      (Book.trB p ((localLog i o.2).filter fun e ↦ e.2.isSome))) (j i).seen := by
    rw [disclosed_congr hss]
    exact dominatedBy_of_kept (Book.kept_dominates hf hfit_i hrep)
  have hUx := extendsAll_startₙ (t := (h, k, k')) hFJ hInv.1 hoff hcJ
  have hag₀' : DbReg.Agrees L' (hwView (hwOn Fi s₀.2.1) (hwView (hwOff Fi s₀.2.1) s₀.1)) := by
    rw [← hwView_split]
    exact hag₀
  have hag' : DbReg.Agrees L' (hwView (hwOn Fi s.2.1) (hwView (hwOff Fi s.2.1) s.1)) := by
    rw [← hwView_split]
    exact hag
  -- the transfer of an owned hit of `i` on the projected databases to the joint event
  have htr : ShadowHit π (startₙ π p A w (h, k, k')) (fun _ _ ↦ strAt p A (table w) (ys w)
        (staticSelₙ π p A (table w) (ys w) (h, k, k')) i)
      (fun _ _ ↦ covAt p A (table w) (ys w) (fun i ↦ Book.visited p (j i)) i) (j i).seen
      (hwView (hwOff Fi s.2.1) s.1) s.2.2 →
      s ∈ bookBad7ₙ (M := Finset (Coord n) × (Fin n → M)) π p A (table w) (ys w)
        (startₙ π p A w (h, k, k')) (h, k, k') j d := by
    intro hh
    unfold ShadowHit at hh
    rw [union_startₙ_hwOff hFJ hInv.1] at hh
    exact mem_shadow7ₙ_of_hit (π := π) (F := startₙ π p A w (h, k, k'))
      (str := strAt p A (table w) (ys w) (staticSelₙ π p A (table w) (ys w) (h, k, k')))
      (cov := covAt p A (table w) (ys w) (fun i ↦ Book.visited p (j i)))
      (d := d) i (fun _ _ ↦ length_le_of_strAt)
      (fun _ ht ↦ by rw [length_of_covAt ht]; omega) (by rw [show d i = (j i).seen from hd]; exact hh) s.2.1
  obtain ⟨hreadF, hcases⟩ := judge_hit_own π p (A i) (table w i) (ys w i) hf
    (W₀ := hwOn Fi s₀.2.1) (W := hwOn Fi s.2.1)
    (A := gStatic (mats p A (table w)) (ys w) π (h, k, k')) (D := hwView (hwOff Fi s.2.1) s.1)
    (D₀ := hwView (hwOff Fi s₀.2.1) s₀.1) (L := L') R (o := o')
    (structTgt := fun _ _ ↦ strAt p A (table w) (ys w)
      (staticSelₙ π p A (table w) (ys w) (h, k, k')) i)
    (covTail := fun _ _ ↦ covAt p A (table w) (ys w) (fun i ↦ Book.visited p (j i)) i)
    (d := (j i).seen) (F' := startₙ π p A w (h, k, k')) (m := s.2.2)
    (visited := Book.visited p (j i)) (Wp := hwOn Fi s.2.1)
    (Ep := hwView (gStatic (mats p A (table w)) (ys w) π (h, k, k'))
      (hwView (hwOff Fi s.2.1) s.1))
    hsafe.1 hsafe₀.1 hc hGs hag₀' hag' hrun hfresh' hlog hUx
    (fun _ _ ho ht ↦ strAt_eq_some_iff.2 ⟨ho, mixed_of_graphTgt ht⟩)
    (fun tl htl ↦ by rw [hpar, hroot] at htl; exact htl)
    (traceShaped _ _ _ _) hdom
    (fun hv hl ↦ (pairSigned_congr hss).2 (Book.visited_signed hf hfit_i hrep _ _ hv hl))
    hsafe.1 (noContact_gStatic hFJ hoff hc) ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
    (fun hl ↦ Book.absent_chain hP hD R hfit_i hsafe _ hl)
    (Book.absent_fleaf hP R hfit_i hrep hsafe)
  rcases hcases with hb | hsur | ⟨hland, lay, hm⟩
  · exact htr hb
  · exact (hSur i hsur).elim
  · set fK := Book.keyF π (Book.total π p (A i) (table w i) (ys w i) (fs w)
      (hwView (hwOff Fi s₀.2.1) s₀.1)) R
    set K : OtsKey := keyAt (index fK (Book.pkF π p (A i) (table w i)
      (Book.total π p (A i) (table w i) (ys w i) (fs w) (hwView (hwOff Fi s₀.2.1) s₀.1)) R)
      (decMessage o'.1.1) (decSignature p o'.1.2)) lay
    have hK : K ∈ activeKeys := mem_activeKeys.2 ⟨_, hland, rfl⟩
    have hsel := Book.sel_eq hf hD hok (R := R) K hK
    rw [hpar] at hm hsel
    exact htr <| hit_of_encodingMatch_own ((hwView (hwOff Fi s₀.2.1) s₀.1).toDbs.fill)
      (fun x hx ↦ keccakTable_withBases_eq _ R x hx) hok.2.2.2.2.2.1 (Book.agree_withBases hD hok R)
      (K := K) (keyMessageValue_length fK _ _ K) hsel.symm hm hreadF hUx

end leaf

end leanSphincs.QuantumGame.Multi.Qrpm

end
