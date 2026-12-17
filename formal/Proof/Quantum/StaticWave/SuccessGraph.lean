module

public import Proof.Quantum.StaticWave.GraphSigner
public import Proof.Quantum.Selection.Good

@[expose] public section

/-!
# A successful graph signature is the uncapped graph signature

`graphSign wcut L` stops the randomizer scan after `L` bases and every counter search after `wcut`
counters. When it returns a signature, the uncapped graph signer (`encodingAttemptLimit` counters,
`digestAttemptLimit` randomizers) returns the same signature, for every table, data and base:

* `accepted_scan_mono`: a longer scan returns the first landing base of a shorter one;
* `encodingsWith_eq_of_isSome`, `assembledWith_eq_of_isSome`: a longer counter search returns the
  first counter of a shorter one, on every layer;
* `graphSign_full`: the agreement. No good table or window condition is assumed: other windows may
  fail.
-/

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Security Security.GraphView Concrete Completeness Prefix Stopped Security.Graph
  Security.PrunedGraph

variable [Params] [ShakeTable]

private theorem map_find?_range_mono {α : Type} {p : ℕ → Bool} {g : ℕ → α} {L k : ℕ} {c : α}
    (h : ((List.range L).find? p).map g = some c) :
    ((List.range (L + k)).find? p).map g = some c := by
  rw [List.range_add, List.find?_append]
  cases hf : (List.range L).find? p with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; rw [Option.some_or]; exact h

/-- A longer scan returns the accepted base of a shorter one. -/
theorem accepted_scan_mono (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (b : Base) {L L' : ℕ} (hL : L ≤ L')
    {cell : Base × HashOutput}
    (h : accepted digestLands (scanTranscript f parameter root message b L) = some cell) :
    accepted digestLands (scanTranscript f parameter root message b L') = some cell := by
  rw [scanTranscript, accepted_grindR_window] at h ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  exact map_find?_range_mono h

/-- A longer counter search returns the counters of a shorter one on every layer. -/
theorem encodingsWith_eq_of_isSome {wcut W : ℕ} (hw : wcut ≤ W) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (data : PublicData) (index : Index)
    (h : (encodingsWith wcut f parameter data index).isSome) :
    encodingsWith W f parameter data index = encodingsWith wcut f parameter data index := by
  unfold encodingsWith allSome at h
  split at h
  · rename_i hall
    unfold encodingsWith
    congr 1
    funext lay
    exact leanSphincs.Quantum.Selection.firstEncoding_mono f parameter lay _ _ _ wcut W 0 hw (hall lay)
  · cases h

/-- A longer counter search assembles the signature of a shorter one. -/
theorem assembledWith_eq_of_isSome {wcut W : ℕ} (hw : wcut ≤ W) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (data : PublicData) (table : HiddenGraph.Table)
    (message : Message) (randomness : Randomness)
    (h : (assembledWith wcut f parameter data table message randomness).isSome) :
    assembledWith W f parameter data table message randomness =
      assembledWith wcut f parameter data table message randomness := by
  unfold assembledWith at h ⊢
  rw [Option.isSome_map] at h
  dsimp only
  rw [encodingsWith_eq_of_isSome hw f parameter data _ h]

/-- **A successful graph signature is the uncapped one**: from any base, if `graphSign wcut L`
signs, the graph signer with the real attempt limits returns the same signature. -/
theorem graphSign_full {wcut L : ℕ} (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (b : Base) (message : Message)
    {σ : Signature} (h : graphSign wcut L f parameter data table b message = some σ) :
    graphSign encodingAttemptLimit digestAttemptLimit f parameter data table b message =
      some σ := by
  unfold graphSign at h ⊢
  cases hacc : accepted digestLands (scanTranscript f parameter data.root message b L) with
  | none => rw [hacc] at h; cases h
  | some cell =>
    rw [hacc] at h
    have h' : assembledWith wcut f parameter data table message (toRand cell.1) = some σ := h
    rw [accepted_scan_mono f parameter data.root message b hL hacc]
    change assembledWith encodingAttemptLimit f parameter data table message (toRand cell.1) =
      some σ
    rw [assembledWith_eq_of_isSome hw f parameter data table message _ (by rw [h']; rfl)]
    exact h'

end leanSphincs.QuantumGame.StaticWave.GraphSigner
