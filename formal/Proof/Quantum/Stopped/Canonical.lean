module

public import Proof.GraphView.Graph
public import Proof.Quantum.Stopped.Concrete
public import Proof.Quantum.Stopped.Joint

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Canonical

open Security Security.Graph Concrete Completeness

variable [Params] (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)

/-- A classical decoder on the range of honest inputs. No inversion work is
charged to the adversary; the decoder is used only to identify the source. -/
noncomputable def decode (x : HashInput) : Option Position := by
  classical
  exact if h : ∃ s, ∃ v, canonicalGraphInput P ots fts s v = x then some h.choose else none

theorem decode_cell (s : Position) (v : CanonicalGraphLabels) :
    decode P ots fts (canonicalGraphInput P ots fts s v) = some s := by
  have h : ∃ t, ∃ w, canonicalGraphInput P ots fts t w = canonicalGraphInput P ots fts s v :=
    ⟨s, v, rfl⟩
  rw [decode, dite_eq_left h]
  obtain ⟨w, hw⟩ := h.choose_spec
  apply congrArg some
  by_contra hn
  exact canonicalGraphInput_separated P ots fts _ _ hn w v hw

/-- The first chain input and each FORS leaf use external expansion values;
all later chain inputs are computed from a single preceding graph output. -/
noncomputable def table : RankedTable Position HashInput HashOutput where
  rank := Position.depth
  deps s := s.children.toFinset
  deps_rank _ _ h := Position.depth_lt_of_mem_children (List.mem_toFinset.mp h)
  cell := canonicalGraphInput P ots fts
  dep s v w h := canonicalGraphInput_congr P ots fts s v w fun c hc ↦
    congrArg truncateHash (h c (List.mem_toFinset.mpr hc))
  addr := decode P ots fts
  addr_cell := decode_cell P ots fts
  sealed s := match s with
    | .chain _ _ _ _ i => i.val = 0
    | .fleaf .. => True
    | _ => False

theorem window_free (root : Digest) (m : Message) (b : Base) (L : ℕ) :
    ∀ x ∈ window (digestAddr P root m) b L, (table P ots fts).addr x = none := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  change decode _ _ _ _ = _
  unfold decode
  split
  · next h =>
      obtain ⟨s, v, he⟩ := h
      exact (messageDigestInput_ne_tweakable P P root m _ s.domain _
        (canonicalPayload_ne ots fts v s) he.symm).elim
  · rfl

/-- A positive-step hidden hash addressed by a concrete query identifies a
single unrevealed, unreconstructible predecessor, regardless of the chain rank. -/
theorem hidden_chain {R : Set Position} {s : Position} {v : CanonicalGraphLabels}
    {l : Layer} {t : TreeIndex} {a : LeafIndex} {i : ChainIndex} {j : ChainStep} (hj : 0 < j.val)
    (ha : decode P ots fts (canonicalGraphInput P ots fts s v) = some (.chain l t a i j))
    (hh : (table P ots fts).HiddenCell R s) :
    let prev := Position.chain l t a i ⟨j.val - 1, by omega⟩
    s = .chain l t a i j ∧ (table P ots fts).deps s = {prev} ∧
      prev ∉ R ∧ (table P ots fts).HiddenCell R prev := by
  rw [decode_cell] at ha
  cases Option.some.inj ha
  have hd : (table P ots fts).deps (.chain l t a i j) =
      {Position.chain l t a i ⟨j.val - 1, by omega⟩} := by
    change (Position.children _).toFinset = _
    simp [Position.children, hj]
  have hu := (RankedTable.hiddenCell_iff_of_unique (T := table P ots fts)
    (s := .chain l t a i j) (p := .chain l t a i ⟨j.val - 1, by omega⟩)
    (Nat.ne_of_gt hj) (by simp [hd])).mp hh
  exact ⟨rfl, hd, RankedTable.not_known_iff.mp hu.2⟩

end leanSphincs.QuantumGame.Stopped.Canonical
