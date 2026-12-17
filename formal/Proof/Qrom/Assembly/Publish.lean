module

public import Proof.Quantum.Stopped.Publish
public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Qrom.Assembly.MassGraph
public import Proof.Qrom.Assembly.EventTargets

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.RankedTable

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {S X Z : Type} [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Zero X] (t : RankedTable S Z X)

/-- A graph row is a function of the vertex and its immediate dependencies, not its ancestors. -/
def footprint (s : S) := insert s (t.deps s)

def pad (T : Finset S) (u : {s // s ∈ T} → X) (s : S) : X :=
  if hs : s ∈ T then u ⟨s, hs⟩ else 0

def instruction (s : S) : LazyProg X Z S (fun _ ↦ X) :=
  .programH (t.footprint s) fun u ↦ (t.cell s (pad _ u), u ⟨s, Finset.mem_insert_self _ _⟩)

theorem realize_instruction (s : S) (v : S → X) :
    (t.instruction s).realize v = .programH (t.cell s v) (v s) := by
  change HwProg.programH (t.cell s (pad _ (restrictTo (t.footprint s) v))) (v s) = _
  congr 1
  refine t.dep _ _ _ fun c hc ↦ ?_
  rw [pad, dite_eq_left (show c ∈ t.footprint s from Finset.mem_insert_of_mem hc)]
  rfl

theorem instruction_matches (s : S) (v : S → X) :
    ProgOf (t.toLazy.hwOf v) ((t.instruction s).realize v) := by
  rw [realize_instruction]
  exact t.toLazy.tableDb_cell v v s

variable {M : Type} {A B : QReg} {α : Type}

abbrev Template (S X Z M : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :=
  tmplSpec X Z S (fun _ ↦ X) M (fun _ ↦ True)

/-- Reveal the coordinates needed to open this row, program it, then run the continuation. -/
noncomputable def emit (s : S) (x : QComp (Template S X Z M) A B α) :
    QComp (Template S X Z M) A B α :=
  revealThen _ (t.footprint s) fun _ ↦ progThen (t.instruction s) trivial x

theorem emit_disc (s : S) {T : Finset S} {x : QComp (Template S X Z M) A B α}
    (hx : Disc x (T ∪ t.footprint s)) : Disc (t.emit s x) T := by
  exact disc_revealThen _ _ _ fun _ ↦ disc_progThen _ _ _ _ Finset.subset_union_right hx

theorem emit_erases (s : S) (v : S → X) {x : QComp (Template S X Z M) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases (t.toLazy.hwOf v) v x y) :
    Erases (t.toLazy.hwOf v) v (t.emit s x) y :=
  Erases.reveal (t.footprint s) (fun _ ↦ progThen (t.instruction s) trivial x)
    (h.program _ trivial (t.instruction_matches s v))

end leanSphincs.QuantumGame.Stopped.RankedTable

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security QuantumBridge Stopped _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable [Params] (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest)

/-- Even `WOTS_PK` needs at most 40 active children plus its own value. At fixed expansion
material no other structural coordinate is disclosed. -/
theorem footprint_le (s : Act) : ((table P ots fts sur).footprint s).card ≤ 41 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_deps_le P ots fts sur s) 1)

/-- The post-disclosure program port cannot match the structural target. -/
theorem installed_cell (v : Act → DigestResponse) (s : Act) :
    ∃ z, ((table P ots fts sur).instruction s).realize v = .programH z (v s) ∧
      Assembly.structTgt P ots fts sur v z = ∅ :=
  ⟨_, (table P ots fts sur).realize_instruction s v, Assembly.structTgt_cell P ots fts sur v s⟩

open scoped ENNReal ComplexOrder
open _root_.Quantum.QuantumRuntime

variable {M : Type} [Fintype M] [DecidableEq M] {A B : QReg} {α : Type}

/-- The trace estimate for actual `runtimeR` templates, rather than a `ViewByOn` hypothesis.
This counts hidden graph dependencies; sealed external secrets are a separate source. -/
theorem hidden_graph_call (m₀ : Finset Act × M)
    (x : QComp (RankedTable.Template Act DigestResponse Address M) A B α) (hx : Disc x ∅)
    (ρ : Matrix (A × HwReg DigestResponse Address (Finset Act × M))
      (A × HwReg DigestResponse Address (Finset Act × M)) ℂ)
    (hp : ρ.PosSemidef) (ht : ENNReal.ofReal ρ.trace.re ≤ 1) (j : ℕ)
    (atCell : ∀ i, (recHwSpec DigestResponse Address Act M).In i ×
      HwReg DigestResponse Address (Finset Act × M) → Option Address) :
    (Fintype.card (Act → DigestResponse) : ℝ≥0∞)⁻¹ * ∑ v : Act → DigestResponse,
      (runtimeR m₀).queryWeight .instruments
        (fun i ↦ diagMass ((table P ots fts sur).secretSet atCell (fun _ p ↦ p.2.2.2.1) v i))
        (realizeT v x) ρ j ≤ (2^160 : ℝ≥0∞)⁻¹ := by
  have hv := viewBy_runtimeR_of_disc .instruments m₀ x ∅ hx (fun _ ↦ ρ)
    (lazy_const _ _) (fun _ ↦ suppAt_empty _ _) j
  exact Mass.avg_queryWeight_secret_graph_le P ots fts sur
    (runtimeR (X := DigestResponse) (Z := Address) m₀) .instruments (fun r ↦ r.2.2.1)
    (fun v ↦ realizeT v x) (fun _ ↦ ρ) (fun _ ↦ hp) (fun _ ↦ ht) j (fun _ ↦ True)
    (hv.viewByOn _) atCell (fun _ _ h ↦ (h trivial).elim)

end leanSphincs.QuantumGame.Qrom.Graph
