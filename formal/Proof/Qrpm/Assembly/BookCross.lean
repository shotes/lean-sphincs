module

public import Proof.Qrpm.Assembly.BookCharge
public import Proof.Qrpm.Assembly.DeployBook
public import Proof.Qrpm.Assembly.ScanExempt
public import Proof.Qrpm.Assembly.ScanTargetCross

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- All three reads of every candidate on a specified trajectory. The two capacity
answers are witnessed; the digest at their address is already exempt in this page. -/
theorem crossings (hp : Prepared π p P T y f t) (m₀ : Finset (@Joint.Coord p.params) × M)
    {A : QReg} (u : Mark M) (m : Req) (w : Word) (j : @Journal p.params)
    (tr : List (Base × HashOutput)) (d : Multiset (@ForsPrice.View p.params))
    (hoff : letI := p.params; ∀ b ∈ tr.map Prod.fst, (frozen (material p P T) π y f).2.1
      (Trial.inState (Trial.dinp p P T y f m b)).1 = none) :
    letI := p.params
    Trial.Crossings (A := A) m₀ π (G₁ π p P T y f t) (G₂ π p P T y f t)
      (Trial.dinp p P T y f m) u p (material p P T) y f (2^72) (tr.map Prod.fst)
      crossingFee crossingFee 0 (bad (M := M) π p P T y f t (j.push (page π p P T y f t m w tr)) d) := by
  let _ := p.params
  constructor
  · exact fun _ _ _ _ _ _ h ↦ h.1.1
  · exact fun _ _ _ _ _ h ↦ h.1
  · exact fun _ _ ↦ crossK_bad_prepared hp m₀ _ le_rfl
  · exact fun h _ _ ↦ crossK'_bad_prepared hp m₀ (Trial.WG₁ (G₁ π p P T y f t h))
      (fun _ _ _ hσ ↦ hσ.1.1) _ le_rfl
  · exact fun h b hb ↦ crossH_page (π := π) (t := t) m₀ (j := j) (r := page π p P T y f t m w tr)
      (b := b) hb rfl (hoff b hb) d h _ _

end leanSphincs.QuantumGame.Qrpm.Book
