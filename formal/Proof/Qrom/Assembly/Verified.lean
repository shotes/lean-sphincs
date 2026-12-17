module

public import Proof.Quantum.StaticWave.Verified
public import Proof.Qrom.Assembly.Ranked

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Graph

open Spec Private StaticWave Stopped QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile)

noncomputable def rankedWin (b : Adversary OnlyH) : ℝ≥0∞ :=
  letI := p.params
  avg fun P ↦ avg fun T ↦ avg fun v ↦ avg fun H ↦
    let G := wired p P T v H
    onLabels p P T (hAct G) b (publicH G) (labels (surT (shakeOf P T) (decSeed zeros)) v)

theorem verified_eq_rankedWin (b : Adversary OnlyH) :
    (avg fun H ↦ avg fun P ↦ avg fun T ↦ verified p P T (hAct H) b (publicH H)) = rankedWin p b := by
  let _ := p.params
  rw [avg_comm]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  refine avg_congr fun T ↦ (ranked_law p P T (fun H ↦ verified p P T (hAct H) b (publicH H))).trans ?_
  refine avg_congr fun v ↦ avg_congr fun H ↦ verified_eq p P T _ _ _ _ fun R ↦ ?_
  have h := GraphSigner.capped_from_table p P T R (wired p P T v H)
  change _ = GraphSigner.fromLabels p P T R _ (labels (surT (shakeOf P T) (decSeed zeros))
    ((Tg p P T).tab (wired p P T v H))) at h
  rwa [wired, RankedTable.tab_fill] at h

theorem private_le_rankedWin (b : Adversary OnlyH) :
    privateWin p b ≤ rankedWin p (Surrogates.forget p b) + Wots.qromWotsLoss p + windowLoss p := by
  rw [← verified_eq_rankedWin]
  exact qrom_private_le_verified p b

end leanSphincs.QuantumGame.Qrom.Graph
