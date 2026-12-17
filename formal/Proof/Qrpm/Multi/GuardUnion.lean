module

public import Proof.Qrpm.Multi.GuardReach
public import Proof.Qrpm.Multi.PreparedHardware
public import Proof.Qrpm.Multi.SkeletonStart

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly GraphRuntime.Staged GraphRuntime.Staged.Pruning Trial Pages
open scoped Classical ENNReal

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

theorem frozen_grade (hn : n ≤ 2^40) :
    letI := p.params
    dbGrade (startHwJ (mats p A T) y π f t) ≤ 2^119 :=
  (dbGrade_startJ_profile p hn _ y π f t.2.1 t.2.2 t.1).trans (by norm_num)

variable {π p A T y f t}

theorem free_middle (hu : UsableAll π p A T y f t) (h : Book.Hist) (x : X)
    (hx : x ∉ guardX π p A T y f t h) :
    letI := p.params
    (startHwJ (mats p A T) y π f t).2.2 x = none := by
  let _ := p.params
  have hx' : x ∉ gXis (mats p A T) y π t.2.1 := fun hm ↦
    hx ((guard_trials π p A T y f t h).1 hm)
  simp only [startHwJ, hwView, frozenJ_eq_fullJ π p A T y f hu.capJ_injective,
    free_rate π p A T y f t h hx, gStatic, ite_eq_right hx', Option.or]

/-- A digest is one padded block, while the first rate of a committed trial is never padded. -/
theorem off_trials (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (y : Fin n → @Round p.params → X) (f : JointKey) (u : Fin n) (m : Req) (b : Base) :
    letI := p.params
    (inState (dinp p (A u) (T u) (y u) f m b)).1 ∉ gRates (mats p A T) y := by
  let _ := p.params
  rw [cell_dinp]
  intro he
  obtain ⟨q,_,hq⟩ := Finset.mem_image.mp he
  exact FixedTrial.hmIn_fst_ne_trialRate (mats p A T q.1).P (dataJ (mats p A T) y q.1)
    q.2.1 q.2.2 Vector.length_toList (Pruning.root_length p (y u)) (m,b) hq.symm

/-- The live projection excludes installed structural rows. Potentially uninstalled rows
are separated by the input layout, not by an assumption on their random rates. -/
theorem free_window {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
    {D : QReg} {ρ : SubState (D × Live.State X Z S M)}
    {B : Triple.Registry X Z} {j : Fin n → @Journal p.params} {L : List Trial.Call}
    (hu : UsableAll π p A T y f t) (hs : letI := p.params; StateJ π p A T y f t B (batchesJ j) L ρ)
    (u : Fin n) (m : Req) (rest : List Base)
    (hf : QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (dinp p (A u) (T u) (y u) f m) rest)) ρ.matrix)
    (hw : Cut.wt ρ ≠ 0) (b : Base) (hb : b ∈ rest) :
    letI := p.params
    (startHwJ (mats p A T) y π f t).2.1 (inState (dinp p (A u) (T u) (y u) f m b)).1 = none := by
  let _ := p.params
  have he := hs.window_off (none_mem_batchesJ j) u m rest hf hw b hb
  simp only [startHwJ, hwView, frozenJ_eq_fullJ π p A T y f hu.capJ_injective, he,
    gStatic, ite_eq_right (off_trials p A T y f u m b), Option.or]

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
