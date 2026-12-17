module

public import Proof.Qrom.Assembly.Mass
public import Proof.Qrom.Assembly.Graph

@[expose] public section

/-!
# The hidden mass of the QROM structural table: `2^-160` per call

`Graph.table P ots fts sur`, the structural table of the 256-bit XOR digest oracle on the retained
positions, carries the 160-bit truncation of each dependency (`Graph.carriedBytes_cell'`: the 20-byte truncation, `low20`). With one source per call (`Mass.sum_queryWeight_secret_one_le`)
the queries counting the cell of a position with a secret dependency weigh `2^-160` per call for
**every** position: chains (one dependency), tree nodes (two), FORS roots (seventeen) and WOTS
public keys (forty) alike; `Graph.sum_carry_le` would charge `|deps| · 2^-160`.

* `sum_queryWeight_secret_graph_le`: one call, summed over the table values;
* `sum_range_queryWeight_secret_graph_le`: the first `n` calls, `n · 2^-160`;
* `avg_queryWeight_secret_graph_le`: one call, averaged over the uniform table.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.Qrom.Mass

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
open _root_.Quantum.Qrom Stopped Graph Security QuantumBridge

variable [Params] (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest)
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- The secret-free carried bytes of an honest cell are the low 20 bytes of each dependency. -/
theorem carriedBytes_low20 : ∀ (s : Act) (v : Act → DigestResponse),
    ∀ c ∈ (table P ots fts sur).deps s,
      carriedBytes ((table P ots fts sur).cell s v) c = low20 (v c) :=
  fun s v c hc ↦ carriedBytes_cell' P ots fts sur s v c hc

/-- **The QROM hidden mass of one call on the structural table**: `2^-160` times the traces,
summed over the table values, whatever the arity of the addressed position. -/
theorem sum_queryWeight_secret_graph_le (lab : R.D → Finset Act)
    (x : (Act → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Act → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (j : ℕ) (Q : spec.Port → Prop)
    (hview : ViewByOn (D := fun _ : Act ↦ DigestResponse) R I Q lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option Address) (hcell : ∀ i p, ¬ Q i → cellAt i p = none) :
    ∑ v, R.queryWeight I
        (fun i ↦ diagMass ((table P ots fts sur).secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      hiddenRate * ∑ v, ENNReal.ofReal (ρ v).trace.re :=
  sum_queryWeight_secret_digest_le (table P ots fts sur) R I lab x ρ hρ j Q hview cellAt hcell
    carriedBytes (carriedBytes_low20 P ots fts sur)

/-- **The QROM hidden mass of the first `n` calls on the structural table**: `n · 2^-160`. -/
theorem sum_range_queryWeight_secret_graph_le (lab : R.D → Finset Act)
    (x : (Act → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Act → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (n : ℕ) (Q : spec.Port → Prop)
    (hview : ∀ j < n, ViewByOn (D := fun _ : Act ↦ DigestResponse) R I Q lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option Address) (hcell : ∀ i p, ¬ Q i → cellAt i p = none) :
    ∑ j ∈ Finset.range n, ∑ v, R.queryWeight I
        (fun i ↦ diagMass ((table P ots fts sur).secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      n * hiddenRate * ∑ v, ENNReal.ofReal (ρ v).trace.re :=
  sum_range_queryWeight_secret_digest_le (table P ots fts sur) R I lab x ρ hρ n Q hview cellAt
    hcell carriedBytes (carriedBytes_low20 P ots fts sur)

/-- **The QROM hidden mass of one call, on average over the uniform structural table**: at most
`2^-160`. -/
theorem avg_queryWeight_secret_graph_le (lab : R.D → Finset Act)
    (x : (Act → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Act → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1) (j : ℕ) (Q : spec.Port → Prop)
    (hview : ViewByOn (D := fun _ : Act ↦ DigestResponse) R I Q lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option Address) (hcell : ∀ i p, ¬ Q i → cellAt i p = none) :
    (Fintype.card (Act → DigestResponse) : ℝ≥0∞)⁻¹ * ∑ v, R.queryWeight I
        (fun i ↦ diagMass ((table P ots fts sur).secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      hiddenRate :=
  avg_le_of_sum_trace_le R ρ hρ1
    (sum_queryWeight_secret_graph_le P ots fts sur R I lab x ρ hρ j Q hview cellAt hcell)

end leanSphincs.QuantumGame.Qrom.Mass

end
