module

public import Proof.Quantum.StaticWave.Surrogates
public import Proof.Quantum.StaticWave.Windows

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Stopped _root_.Quantum
open scoped ENNReal

variable (p : Profile) (H : Hash) (P : Word) (T : Table)

/-- The actual game with one private start per message and a bounded scan, even
on tables that fail the cutoff. Exhaustion returns `none`, not a fresh draw. -/
def boundedHonest (R : Bases) : Honest :=
  { detached p H P T zeroBases with
    sign := fun m ↦ ((Digest.engine p H P T id).scan m (base (R m)) (Digest.read p H P T)).answer }

variable {I : Type} {Rg : I → QReg} (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg)

theorem bounded_eq_scan :
    avg (fun R ↦ winOf O (boundedHonest p H P T R) a) = scanWin p H P T O a := by
  let e := Digest.engine p H P T id
  let f := Digest.read p H P T
  let reply' := fun (m : Req) (w : Word) ↦ (e.scan m (base w) f).answer
  let h := detached p H P T zeroBases
  rw [avg_winOf_const (h := boundedHonest p H P T) (pk := h.pk) (v := h.verify) (f := reply')
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) O a]
  refine tsum_congr fun o ↦ ?_
  rw [← e.check_eq_lazy f base reply' (fun _ _ ↦ rfl) o.2 (start f) (fun _ ↦ none) rfl
    (fun _ ↦ rfl)]
  rfl

/-- The eight standard targets are available at initialization, not after
the first successful reply. No change is made to verification or freshness. -/
noncomputable def announced : ℝ≥0∞ :=
  avg fun R ↦ winOf O (Surrogates.reveal p T (boundedHonest p H P T R)) a

theorem announced_forget :
    announced p H P T O (Surrogates.forget p a) = scanWin p H P T O a := by
  unfold announced
  simp only [Surrogates.project]
  exact bounded_eq_scan p H P T O a

theorem announced_le (A : Action Rg) : announced p H P T (unitaryOracle A) a ≤ 1 :=
  avg_le fun _ ↦ Compare.win_le_one A _ a

end leanSphincs.QuantumGame.StaticWave
