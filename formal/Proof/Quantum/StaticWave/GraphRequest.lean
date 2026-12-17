module

public import Proof.Quantum.StaticWave.GraphCalls

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Wots Stopped Concrete Security Security.GraphView Security.Graph QuantumBridge
  Security.PrunedGraph leanSphincs.Quantum Qrpm.Core

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (Y : @CanonicalGraphLabels p.params) (m : Req)

noncomputable def request : Calls Resp :=
  letI := p.params
  Option.map encSignature <$> graphCalls (Qrom.Graph.parT (shakeTable P T) privSeed) (publicData Y)
    (HiddenGraph.coordinates (Qrom.Graph.otsT (shakeTable P T) privSeed)
      (Qrom.Graph.ftsT (shakeTable P T) privSeed) Y) (2^19) (Truncation.scanCutoff p)
        (base (R m)) (decMessage m)

theorem eval_request (G : Private.Hash) :
    (request p P T R Y m).eval (answer (keccakTable G)) = fromLabels p P T R G Y m := by
  let _ := p.params
  rw [request, Prog.eval_map, eval_graphCalls]
  rfl

/-- Every execution, not just every successful signature, obeys this call bound. -/
theorem within_request :
    Within (request p P T R Y m) (limit p + @numLayers p.params * 2^19) := by
  let _ := p.params
  have he : limit p = Truncation.scanCutoff p := by cases p <;> rfl
  rw [he]
  exact within_map (within_graphCalls ..) _

theorem all_requests : p.limit * (limit p + @numLayers p.params * 2^19) + 920 ≤ 2^46 := by
  cases p <;> decide

theorem single_block (x : Input) : x.val.length < 136 := by
  have := x.property
  omega

theorem unaddressed [Params] (x : Input) : Qrom.Graph.posOf (address x.val) = none := by
  have := x.property
  exact Qrom.Graph.posOf_address_eq_none (by omega) fun k ↦ by omega

end leanSphincs.QuantumGame.StaticWave.GraphSigner
