module

public import Proof.Quantum.Stopped.GradesPrior
public import Proof.Quantum.Stopped.Bridge
public import Proof.Qrom.Simulate
public import Proof.Quantum.Curves.Rates

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Private QuantumBridge Stopped Stopped.Grades _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable (p : Profile) (H : Digests) (P : Word) (T : Table)

def label (d : Digest.Cell) : Address := address (Digest.wire p (publicH H) P T d)

theorem label_injective : Function.Injective (label p H P T) := by
  have hl : ∀ d, (Digest.wire p (publicH H) P T d).length ≤ 842 := by
    intro d
    have hr := (key_spec p (publicH_length H) P T zeroBases).2.2.2.2.2
    exact (length_addr (P := P.toList) Vector.length_toList hr d.1 d.2).trans_le (by decide)
  exact fun d e h ↦ Digest.wire_injective p _ _ _ (address_inj (hl d) (hl e) h)

/-- No previous digest table is hidden here. Work with the actual XOR addresses
of every prior quantum query or program in the basis database. -/
theorem prior {α : Type} [Fintype α] (m : α → Req) (D W : α → Database Address DigestResponse)
    {q K : ℕ} (hk : K ≤ 2 ^ 46) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (hsize : ∀ a, 0 < (σ a a).re → (D a).size + (W a).size ≤ q + K) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ supp (D a) ∪ supp (W a),
      d ∈ window (fun r ↦ label p H P T (m a, r)) b (limit p)} σ) ≤
      priorRate (q + 2 ^ 46) (limit p) * ENNReal.ofReal σ.trace.re := by
  refine avg_diagMass_window_le_adaptive (fun a r ↦ label p H P T (m a, r))
    (fun _ _ _ h ↦ (Prod.mk.inj (label_injective p H P T h)).2) _ (limit p) hσ ?_
  exact fun a ha ↦ (Finset.card_union_le _ _).trans ((hsize a ha).trans (Nat.add_le_add_left hk _))

end leanSphincs.QuantumGame.Qrom.Assembly
