module

public import Proof.Qrom.Multi.ScanCells
public import Proof.Qrom.Multi.Entry
public import Proof.Quantum.Multi.Lens

@[expose] public section

/-!
# The lifted signers and setups do not touch live cells

The keyed live exclusion of all users is `excl (loc (pars p A (restrict w)) (datas p A
(restrict w))) t`: every cell outside the digest fibers of the keys not yet requested. A lifted
stage of user `u` acts on the same physical cells as the local stage (`priorCost_recPort`), so
the local freeness of `ScanCells` transfers.

* `setup_live`: the setup prefix of all users is free for the live prior cost of the empty memo.
* `issue_live_lift`: the lifted signing block of user `u` is free for the live prior cost at any
  memo under which `(u, m)` is requested, on every path.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave QuantumBridge Spec Security Security.GraphView Concrete
  Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.PriorGrade _root_.Quantum
  _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key excl)
open Scan (loc pars datas)

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S : Type} [DecidableEq S] {M : Type}

/-- **A lifted port has the prior cost of the local port**: reads and programs keep their
physical cell. -/
theorem priorCost_recPort (E : Finset Z) (u : Fin n) (i : (recHwSpec X Z S M).Port) :
    priorCost E (recPort u i) = priorCost E i := by
  rcases i with ((i | c) | c) | T
  · cases i <;> rfl
  · cases c <;> rfl
  · cases c <;> rfl
  · rfl

variable {s : QuantumOracleSpec.{0, 0}} {B : QReg} {κ : s.Port → ℕ}

theorem seqUnit_cost : ∀ {n : ℕ} {f : Fin n → QComp s B B Unit},
    (∀ u, IFreeM.IsChargeBound (f u) (portCharge κ) 0) →
      IFreeM.IsChargeBound (seqUnit n f) (portCharge κ) 0
  | 0, _, _ => IFreeM.isChargeBound_pure _ _
  | _ + 1, _, h => FreeM₂.isChargeBound_bind (n₂ := 0) (h 0) fun _ ↦ seqUnit_cost fun u ↦ h u.succ

end ports

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)

/-- The keyed live exclusion of the users of `w` at memo `t`. -/
noncomputable abbrev liveExcl (t : Memo (Key n)) : Finset Address :=
  letI := p.params
  excl (loc (pars p A (restrict w)) (datas p A (restrict w))) t

/-- **The setup prefix is free** for the live prior cost of the empty memo. -/
theorem setup_live :
    letI := p.params
    IFreeM.IsChargeBound (setupPrefix p A w) (portCharge (priorCost (liveExcl p A w fun _ ↦ none)))
      0 := by
  let _ := p.params
  refine seqUnit_cost fun u ↦ isChargeBound_liftR u (priorCost_recPort _ u) ?_
  exact Scan.setup_free p (A u) (restrict w u) _ fun _ hz ↦ Scan.cellCost_short _ _ _ hz

variable {good' : LazyProg DigestResponse Address (@Coordₙ p.params n)
  (TagVal (n := n) (@Val p.params)) → Prop}

/-- **The lifted signing block of a requested key is free** for the keyed live prior cost, on
every path, under distinct public fields. -/
theorem issue_live_lift (hA : Function.Injective A) (u : Fin n)
    (hg : ∀ q : LazyProg DigestResponse Address (@Coord p.params) (@Val p.params),
      True → good' (tagProg u q))
    (word : Word) {t : Memo (Key n)} {m : Req} (hm : t (u, m) ≠ none) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (liftT u hg (Staged.issue p (A u) (restrict w u) word m B)))
      (portCharge (priorCost (liveExcl p A w t))) 0 := by
  let _ := p.params
  exact isChargeBound_realizeT_liftT u hg (priorCost_recPort _ u) w
    (Scan.issue_live p A (restrict w) hA u word hm B)

end leanSphincs.QuantumGame.Multi.Shared
