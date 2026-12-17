module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Selection.Qrom

@[expose] public section

open Quantum.Qrom OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.Selection

open QuantumBridge Security

/-- The representation change is on table values, not on the group operation of the oracle. -/
def readTable : (Address → DigestResponse) ≃ (Address → HashOutput) :=
  Equiv.arrowCongr (Equiv.refl Address) (bitsEquiv 256).symm

variable [Params]

theorem address_inj_short (x y : HashInput) (hx : Short.IsShort x) (hy : Short.IsShort y) :
    address x = address y → x = y := by
  have h : Short.bound = 842 := by rw [Short.bound, hashBytes_eq, numChains_eq]
  unfold Short.IsShort at hx hy
  rw [h] at hx hy
  exact address_inj hx hy

def xorTable (H : Address → DigestResponse) : QueryImpl HashSpec Id := tableOf address (readTable H)

theorem xorTable_apply (H : Address → DigestResponse) (x : HashInput) :
    xorTable H x = (bitsEquiv 256).symm (H (address x)) := rfl

/-- Static WOTS bound on the concrete finite address space and actual XOR answer registers.
No assumption on the choice of the fixed SHAKE table, parameter or seed. -/
theorem prob_not_wotsGood_xor [ShakeTable] [SampleableType (Address → DigestResponse)]
    (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let H ← $ᵗ (Address → DigestResponse)}[¬WotsGood (xorTable H) parameter seed] ≤
      (keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff := by
  let _ := SampleableType.ofFintype (Address → HashOutput)
  exact (SampleableType.prEvent_uniformSample_equiv readTable
      (fun h ↦ ¬WotsGood (tableOf address h) parameter seed)).trans_le
    (prob_not_wotsGood_le address address_inj_short parameter seed)

end leanSphincs.Quantum.Selection

end
