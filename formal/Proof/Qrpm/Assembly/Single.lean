module

public import Proof.Qrpm.Assembly.PathSupport
public import Proof.Qrpm.Assembly.MassLoad
public import Proof.Qrpm.Assembly.EligiblePerm

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable [Params]

/-- Overapproximate the hidden first blocks by a domain and a single digest.
This family is independent of both the sampled graph and the private chunks. -/
abbrev Single := Position × Digest

noncomputable def block (A : PublicParameter) (l : Single) : X :=
  (blocks (tweakableHashInput A l.1.domain (bytesLE hashBytes l.2))).getD 0 0

noncomputable def masks (A : PublicParameter) (π : Equiv.Perm (X × Z)) :
    Mass.LabCells X Z Single JointKey where
  blkX _ := block A
  rateX f l := (π (block A l, (keys f).1 (block A l))).1
  capZ f l := gcap (keys f).2 (π (block A l, (keys f).1 (block A l)))

def Unique (A : PublicParameter) (π : Equiv.Perm (X × Z)) (f : JointKey) : Prop :=
  Function.Injective ((masks A π).rateX f) ∧ Function.Injective ((masks A π).capZ f)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
