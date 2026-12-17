module

public import Proof.Qrpm.Assembly.Single
public import Proof.Qrom.Assembly.SecretChunkLocs

@[expose] public section

/-!
# A lone round is entered at one single-block label

A round whose path is a single block with an undisclosed private input (`Lone`) is entered at the
first block `block mat.P l` of one single-digest label `l : Single` (`lone_block`). The missing
source of the label (`src`) is the location of the secret of a keyed position, or the last round of
the only child of any other position; the label's digest is the word of that location, or the
truncated label of that round.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete _root_.Quantum _root_.Quantum.Sponge
open Qrom.Assembly.Chunks (locOf digestOf shakeBytes_profile)
open scoped ENNReal Classical

section single

variable [Params]

/-- The joint coordinate a single-block label is missing: the location of a keyed position's
secret, or the last round of its first child. -/
noncomputable def src (hsb : shakeBytes = 20480) (l : Single) : Paths.Joint.Coord :=
  match locOf hsb l.1 with
  | some c => .inr c
  | none => .inl (.inl (lastR (l.1.children.headD l.1)))

/-- The missing source of a label is never a key coordinate. -/
theorem src_not_key (hsb : shakeBytes = 20480) (l : Single) (x : X ⊕ X) :
    src hsb l ≠ .inl (.inr x) := by
  unfold src
  split <;> simp

/-- A keyed position has no children. -/
theorem children_of_locOf (hsb : shakeBytes = 20480) {s : Position} {c : Qrom.Assembly.Chunks.Loc}
    (h : locOf hsb s = some c) : s.children = [] := by
  cases s with
  | chain l t a i j =>
      simp only [locOf] at h
      split at h
      · rename_i hj
        simp [Position.children, hj]
      · cases h
  | fleaf => rfl
  | _ => simp [locOf] at h

/-- The payload of a keyed position at the proofs' SHAKE table is the word of its location. -/
theorem slots_keyed (hsb : shakeBytes = 20480) (P : Word) (T : Table) (seed : MasterSeed)
    (L : CanonicalGraphLabels) {s : Position} {c : Qrom.Assembly.Chunks.Loc}
    (h : locOf hsb s = some c) :
    canonicalGraphSlots (Qrom.Graph.otsT (Wots.shakeTable P T) seed)
        (Qrom.Graph.ftsT (Wots.shakeTable P T) seed) L s =
      [digestOf (Qrom.Assembly.Chunks.split T c)] := by
  cases s with
  | chain l t a i j =>
      simp only [locOf] at h
      split at h
      · rename_i hj
        cases h
        simp only [canonicalGraphSlots, hj, ↓reduceIte,
          Qrom.Assembly.Chunks.otsT_eq P T hsb seed l t a i]
      · cases h
  | fleaf idx κ lf =>
      cases h
      simp only [canonicalGraphSlots, Qrom.Assembly.Chunks.ftsT_eq P T hsb seed idx κ lf]
  | _ => simp [locOf] at h

/-- The payload of an unkeyed position is the truncated labels of its children. -/
theorem slots_open (hsb : shakeBytes = 20480)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (L : CanonicalGraphLabels) {s : Position} (h : locOf hsb s = none) :
    canonicalGraphSlots ots fts L s = s.children.map fun c ↦ truncateHash (L c) := by
  cases s with
  | chain l t a i j =>
      simp only [locOf] at h
      split at h
      · cases h
      · rename_i hj
        simp only [canonicalGraphSlots, hj, ↓reduceIte]
  | fleaf => simp [locOf] at h
  | _ => rfl

/-- A first round whose payload is one digest is entered at the block of that label. -/
theorem xp_single (M : Mat) (y : Paths.Round → X) (r : Paths.Round) (h0 : r.1.2.val = 0)
    {d : Digest} (hs : canonicalGraphSlots M.ots M.fts (lab M y) r.1.1 = [d]) :
    xp M y r = block M.P (r.1.1, d) := by
  simp only [xp, h0, xpAt, bl, canonicalGraphInput, hs, block]
  exact congrArg (fun z ↦ (blocks (tweakableHashInput M.P r.1.1.domain z)).getD 0 0)
    (List.flatMap_singleton _ _)

theorem split_table (w : World) (c : Qrom.Assembly.Chunks.Loc) :
    Qrom.Assembly.Chunks.split (table w) c = w (.inr c) :=
  congrFun (Qrom.Assembly.Chunks.split.apply_symm_apply fun c ↦ w (.inr c)) c

end single

/-- **A lone round is entered at one single-block label**, whose missing source is undisclosed
and whose digest is the word of that location or the truncated label of that round. -/
theorem lone_block (p : Profile) (P : Word) (w : @World p.params) (d : @Ledger p.params)
    (r : @Paths.Round p.params) (hl : letI := p.params; Lone (shakeBytes_profile p) d r) :
    letI := p.params
    let mat := material p P (table w)
    ∃ l : Single, xp mat (ys w) r = block mat.P l ∧ src (shakeBytes_profile p) l ∉ d.2 ∧
      ((∃ c, src (shakeBytes_profile p) l = .inr c ∧ (w (.inr c)).toList = bytesLE hashBytes l.2) ∨
        (∃ t, src (shakeBytes_profile p) l = .inl (.inl t) ∧
          truncateHash (out256 (ys w t)) = l.2)) := by
  let _ := p.params
  intro mat
  obtain ⟨hn, hc⟩ := hl
  have h0 : r.1.2.val = 0 := by
    have := r.2
    omega
  rcases hc with ⟨c, hloc, hd⟩ | ⟨c, hch, hact, hd⟩
  · have hs : src (shakeBytes_profile p) (r.1.1, digestOf (w (.inr c))) = .inr c := by
      simp only [src, hloc]
    refine ⟨(r.1.1, digestOf (w (.inr c))), xp_single mat (ys w) r h0 ?_, ?_, Or.inl ⟨c, hs, ?_⟩⟩
    rotate_left
    · rw [hs]
      exact hd
    · exact (Qrom.Assembly.Chunks.bytesLE_digestOf _).symm
    rw [← split_table w c]
    exact slots_keyed (shakeBytes_profile p) P (table w) Wots.privSeed _ hloc
  · have hloc : locOf (shakeBytes_profile p) r.1.1 = none := by
      cases h : locOf (shakeBytes_profile p) r.1.1 with
      | none => rfl
      | some c' => simp [children_of_locOf _ h] at hch
    have hs : src (shakeBytes_profile p) (r.1.1, truncateHash (out256 (ys w (lastR c)))) =
        .inl (.inl (lastR c)) := by
      simp only [src, hloc, hch, List.headD_cons]
    refine ⟨(r.1.1, truncateHash (out256 (ys w (lastR c)))), xp_single mat (ys w) r h0 ?_,
      ?_, Or.inr ⟨lastR c, hs, rfl⟩⟩
    · have ho : mat.ovr c = none := by simp [mat, material, hact]
      rw [slots_open (shakeBytes_profile p) _ _ _ hloc, hch]
      simp only [List.map_cons, List.map_nil, lab, ho]
      rfl
    · rw [hs]
      exact hd

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
