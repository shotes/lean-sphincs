module

public import Proof.Qrom.Hidden

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open Spec Private Compare QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

noncomputable def extracted (p : Profile) (v : Option Slot → ExpansionResponse) (H : Digests) :=
  middle p (publicH H) (Pof (v none)) (Kof (v none)) (Tof v)

theorem middleWin_eq (p : Profile) (a : Adversary Ports) :
    middleWin p a = avg fun H ↦ avg fun X ↦ avg fun v ↦ win (romAct H X) (extracted p v H) a := by
  conv_rhs => rw [avg_comm]
  refine avg_congr fun X ↦ ?_
  let W := fun H P k T ↦ win (romAct H X) (middle p (publicH H) P k T) a
  have eq (H : Digests) : (avg fun v ↦ win (romAct H X) (extracted p v H) a) =
      avg fun P ↦ avg fun T ↦ avg fun k ↦ W H P k T := by
    refine (avg_keys (W H)).trans (avg_congr fun P ↦ ?_)
    rw [avg_comm]
  rw [avg_congr eq]
  conv_rhs => rw [avg_comm]
  exact avg_congr fun P ↦ avg_comm _

theorem hop_eq (q : ℕ) : hop q = 2 * q / 2 ^ 128 := by
  have h (x : ℝ≥0∞) : ((x ^ 2)⁻¹) ^ (2⁻¹ : ℝ) = x⁻¹ := by
    rw [ENNReal.inv_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hop, show (2 : ℝ≥0∞) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul], h, div_eq_mul_inv]

theorem square_of_root {x : ℝ≥0∞} : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end leanSphincs.QuantumGame.Qrom
