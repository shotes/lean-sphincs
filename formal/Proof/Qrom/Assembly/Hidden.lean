module

public import Proof.Qrom.Assembly.Ready
public import Proof.Qrom.Assembly.JointHybrid

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private StaticWave GraphSigner Chunks Coordinates Spec _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Support
open scoped ENNReal Kronecker

variable (p : Profile) (P : Word) (R : Bases) (m : @Selector.Memory p.params)
  {b : Adversary OnlyH} {q : ℕ}

/-- No structural hardwires at initialization. Each installed row is reconstructed
and programmed by the template, not read out of the underlying random oracle. -/
noncomputable def compressed (b : Adversary OnlyH) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  avg fun w : World ↦
    (runtimeR (∅, m)).evalDist₂ .instruments (realizeT w (programmed p P R b)) (SubState.basis ()) Won

theorem hybrid (hb : Bounded b q p.limit) :
    letI := p.params
    avg (fun T ↦ avg fun v ↦ programmedWin p P T R b v m) ≤
      ((compressed p P R m b) ^ (2⁻¹ : ℝ) + 2 * q / 2^80 +
        (Curves.Qrom.budget p q).reads) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have h := JointHybrid.uavg_win_le_budget p P (∅,m) (programmed p P R b)
    (programmed_legal p P R b).disc q (programmed_sponge p P R hb) (programmed_reads p P R hb)
    (fun w ↦ safe_initial (∅,m) (programmed_safe p P R b w) _ (by
      rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
    (fun w ↦ safe_initial (∅,m) (programmed_safe p P R b w) _ (by
      rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
  refine le_trans (le_of_eq ?_) h
  let e := splitEquiv fun _ : Graph.Act ↦ DigestResponse
  let f := fun x : (Graph.Act → DigestResponse) × Table ↦ programmedWin p P x.2 R b x.1 m
  refine (avg_comm (fun T v ↦ programmedWin p P T R b v m)).trans ((avg_prod f).symm.trans ?_)
  refine (avg_equiv e.symm f).symm.trans (avg_congr fun w ↦ ?_)
  change programmedWin p P (tab w) R b (rows w) m = _
  rw [programmedWin, assign_rows_tab]

/-- Structural hiding for arbitrary signing and sponge interleavings. `m` is the
initial selector/exemption register, not an auxiliary hypothesis on the adversary. -/
theorem rankedWin_le_compressed (hb : Bounded b q p.limit) :
    Graph.rankedWin p b ≤ avg fun P ↦ avg fun R ↦
      ((compressed p P R m b) ^ (2⁻¹ : ℝ) + 2 * q / 2^80 +
        (Curves.Qrom.budget p q).reads) ^ 2 := by
  let _ := p.params
  refine (rankedWin_le_programmed p b m).trans (avg_mono fun P ↦ ?_)
  rw [avg_comm]
  exact avg_mono fun R ↦ hybrid p P R m hb

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
