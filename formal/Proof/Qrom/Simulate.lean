module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Compile.Basic
public import Proof.Quantum.Games.Average
public import Proof.Quantum.Games.Private

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Spec Private
open scoped ENNReal

abbrev Digests := Address → DigestResponse
abbrev Expansions := Address → ExpansionResponse
abbrev Ports := romReg Address
abbrev OnlyH : Unit → QReg := fun _ ↦ QReg.of (Address × DigestResponse)

def publicH (H : Digests) : Hash := fun x ↦ bytesLE 32 ((bitsEquiv 256).symm (H (address x)))

theorem publicH_length (H : Digests) (x : Bytes) : (publicH H x).length = 32 := by
  simp [publicH, bytesLE]

def hAct (H : Digests) : Action OnlyH := fun _ ↦ oracleEquiv H

/-- `X` is sampled once. This compiler gets that function, but no advice depending on H or on
any of the private tables used to sign. -/
noncomputable def hideX (X : Expansions) : Compiler Ports OnlyH 1 where
  blk
    | false => callBlock (R := OnlyH) ()
    | true => localPerm (C := Ports true) (oracleEquiv X)
  cost
    | false => isTotalQueryBound_callBlock (R := OnlyH) ()
    | true => (isTotalQueryBound_localPerm (R := OnlyH) (C := Ports true)
        (oracleEquiv X)).mono (Nat.zero_le _)

theorem x_cost (X : Expansions) : QuantumComp.IsTotalQueryBound ((hideX X).blk true) 0 :=
  isTotalQueryBound_localPerm (R := OnlyH) (C := Ports true) (oracleEquiv X)

theorem hideX_correct (H : Digests) (X : Expansions) :
    (hideX X).oracle (unitaryOracle (hAct H)) = unitaryOracle (romAct H X) := by
  apply Compiler.oracle_unitary
  rintro (_ | _)
  · exact run₂_callBlock (unitaryOracle (hAct H)) ()
  · exact run₂_localPerm (unitaryOracle (hAct H)) (C := Ports true) (oracleEquiv X)

theorem law_hideX (H : Digests) (X : Expansions) (h : Honest) (a : Adversary Ports) :
    law (hAct H) h ((hideX X).compile a) = law (romAct H X) h a := by
  rw [law, law, Compiler.lawOf_compile, hideX_correct]

theorem bounded_hideX (X : Expansions) {q s : ℕ} {a : Adversary Ports} (ha : Bounded a q s) :
    Bounded ((hideX X).compile a) q s := by simpa using (hideX X).bounded ha

/-- Only `H` remains in the direct interface. -/
noncomputable def privateWin (p : Profile) (b : Adversary OnlyH) : ℝ≥0∞ :=
  avg fun H : Digests ↦ avg fun P ↦ avg fun T ↦ avg fun R ↦
    win (hAct H) (detached p (publicH H) P T R) b

noncomputable def middleWin (p : Profile) (a : Adversary Ports) : ℝ≥0∞ :=
  avg fun X : Expansions ↦ avg fun P ↦ avg fun T ↦ avg fun H : Digests ↦ avg fun k ↦
    win (romAct H X) (middle p (publicH H) P k T) a

noncomputable def idealWin (p : Profile) (a : Adversary Ports) : ℝ≥0∞ :=
  avg fun X : Expansions ↦ avg fun P ↦ avg fun T ↦ avg fun H : Digests ↦ avg fun R ↦
    win (romAct H X) (detached p (publicH H) P T R) a

theorem idealWin_eq (p : Profile) (a : Adversary Ports) :
    idealWin p a = avg fun X ↦ privateWin p ((hideX X).compile a) := by
  refine avg_congr fun X ↦ ?_
  unfold privateWin
  conv_rhs => rw [avg_comm]
  refine avg_congr fun P ↦ ?_
  conv_rhs => rw [avg_comm]
  refine avg_congr fun T ↦ avg_congr fun H ↦ avg_congr fun R ↦ ?_
  rw [win, win, Compiler.winOf_compile, hideX_correct]

end leanSphincs.QuantumGame.Qrom
