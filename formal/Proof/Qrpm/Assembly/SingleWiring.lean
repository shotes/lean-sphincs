module

public import Proof.Qrpm.Assembly.SinglePath
public import Proof.Qrpm.Assembly.SingleFiber
public import Proof.Qrpm.Assembly.SingleLoad
public import Proof.Qrpm.Assembly.SingleSources

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
open Qrom.Assembly.Chunks (shakeBytes_profile)
open scoped ENNReal Classical

section round
variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Paths.Round → X) (f : JointKey)

theorem first_mid (r : Paths.Round) (h : nBlk r.1.1 = 1) :
    midAt mat π y f r = π (xp mat y r, (keys f).1 (xp mat y r)) := by
  have ht := r.2
  rw [h] at ht
  have hz : r.1.2.val = 0 := by omega
  rw [midAt, xp, hz, entr, xpAt, mid, zero_add]

theorem first_cap (r : Paths.Round) (h : nBlk r.1.1 = 1) :
    capAt mat π y f r = gcap (keys f).2 (π (xp mat y r, (keys f).1 (xp mat y r))) := by
  rw [capAt, first_mid π mat y f r h]
  rfl

end round

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)

noncomputable def param : @PublicParameter p.params :=
  letI := p.params
  (material p P (Classical.arbitrary Table)).P

theorem param_eq (T : Table) : letI := p.params; (material p P T).P = param p P :=
  par_congr p P (Classical.arbitrary Table) T

noncomputable def allMasks (w : @World p.params) : Hw X Z :=
  letI := p.params
  frozen (material p P (table w)) π (ys w) (fs w)

noncomputable def enabled (w : @World p.params) : Prop :=
  letI := p.params
  Unique (param p P) π (fs w)

noncomputable def layer (w : @World p.params) : Hw X Z :=
  if enabled π p P w then allMasks π p P w else hwEmpty X Z

def absentH (w : @World p.params) : Set Z :=
  {z | enabled π p P w ∧ ((allMasks π p P w).1 z).isSome}

def absentK (w : @World p.params) : Set X :=
  {x | enabled π p P w ∧ ((allMasks π p P w).2.1 x).isSome}

def absentK' (w : @World p.params) : Set X :=
  {x | enabled π p P w ∧ ((allMasks π p P w).2.2 x).isSome}

theorem covers (w : @World p.params) : Covers (layer π p P w) (absentH π p P w)
    (absentK π p P w) (absentK' π p P w) := by
  unfold layer
  split
  · rename_i he
    exact ⟨fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩,
      fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩, fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩⟩
  · exact ⟨fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩

theorem unchanged (l : @Single p.params) (w : @World p.params)
    (x : letI := p.params; Values (src (shakeBytes_profile p) l)) :
    letI := p.params
    fs (Function.update w (src (shakeBytes_profile p) l) x) = fs w := by
  let _ := p.params
  funext t
  exact Function.update_of_ne (src_not_key (shakeBytes_profile p) l t).symm _ _

private theorem pocket [Params] (w : World) (a : Digest) (s : Paths.Joint.Coord)
    (h : (∃ c, s = .inr c ∧ (w (.inr c)).toList = bytesLE hashBytes a) ∨
      (∃ t, s = .inl (.inl t) ∧ truncateHash (out256 (ys w t)) = a)) :
    w s ∈ fiber a s := by
  rcases h with ⟨c,rfl,hc⟩ | ⟨t,rfl,ht⟩
  · change w (.inr c) ∈ Finset.univ.filter (fun x : Word ↦ x.toList = bytesLE hashBytes a)
    simpa using hc
  · change w (.inl (.inl t)) ∈ Finset.univ.filter (fun x : X ↦ truncateHash (out256 x) = a)
    simpa [ys] using ht

theorem carried (w : @World p.params) (d : @Ledger p.params) (r : @Paths.Round p.params)
    (hl : letI := p.params; Lone (shakeBytes_profile p) d r) :
    letI := p.params
    let s := src (shakeBytes_profile p)
    let mat := material p P (table w)
    ∃ l : Single, xp mat (ys w) r = block (param p P) l ∧ s l ∉ d.2 ∧ w (s l) ∈ fiber l.2 (s l) := by
  let _ := p.params
  obtain ⟨l,he,hn,h⟩ := lone_block p P w d r hl
  refine ⟨l, he.trans (congrArg (fun A ↦ block A l) (param_eq p P (table w))), hn, ?_⟩
  exact pocket w l.2 _ h

def valid {M : Type} (w : @World p.params) (a : HwReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) : Prop :=
  letI := p.params
  Witnessed π (material p P (table w)) (ys w) (fs w) (shakeBytes_profile p) (Support.proj a)

/-- A single hidden source of weight `2^-160` per call, not per round or rank. -/
noncomputable def sources (M : Type) :
    letI := p.params
    Mass.Sources X Z Paths.Joint.Coord M Paths.Joint.Coord Values (fun a ↦ a.2.2.1)
      (valid π p P) (absentH π p P) (absentK π p P) (absentK' π p P) ((2 ^ 160 : ℝ≥0∞)⁻¹) := by
  let _ := p.params
  refine Mass.singleSources (masks (param p P) π) (src (shakeBytes_profile p)) (fun l ↦ fiber l.2)
    (Unique (param p P) π) fs (unchanged p)
    (fun _ h ↦ ⟨h.2, block_injective _, h.1⟩) (valid π p P) _ _ _ ?_ ?_ ?_ _ (fun l ↦ fiber_rate l.2)
  · intro w z a h hz hn
    obtain ⟨r,he,hl⟩ := h.2.2 z hz.2 hn
    obtain ⟨l,hh,hu,hb⟩ := carried p P w (Support.proj a) r hl
    refine ⟨hz.1,l,?_,hu,hb⟩
    rw [first_cap _ _ _ _ _ hl.1, hh] at he
    exact he
  · intro w x a h hx hn
    obtain ⟨r,he,hl⟩ := h.1 x hx.2 hn
    obtain ⟨l,hh,hu,hb⟩ := carried p P w (Support.proj a) r hl
    exact ⟨hx.1,l,hh.symm.trans he,hu,hb⟩
  · intro w x a h hx hn
    obtain ⟨r,he,hl⟩ := h.2.1 x hx.2 hn
    obtain ⟨l,hh,hu,hb⟩ := carried p P w (Support.proj a) r hl
    refine ⟨hx.1,l,?_,hu,hb⟩
    rw [first_mid _ _ _ _ _ hl.1, hh] at he
    exact he

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
