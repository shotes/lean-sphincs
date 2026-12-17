module

public import Proof.Quantum.StaticWave.GraphPublic
public import Proof.Quantum.Selection.Trials
public import Proof.Qrpm.Assembly.CoreRead

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Wots Stopped Concrete Completeness Security Security.GraphView
  Security.Graph Security.PrunedGraph leanSphincs.Quantum Qrpm.Core

/-- The graph signer has no structural reads. Both possible inputs fit a single Keccak block. -/
abbrev Input := {x : HashInput // x.length = 66 ∨ x.length = 120}
abbrev Calls := Prog Input HashOutput

section program

variable {Q A α β : Type}

theorem within_mono {x : Prog Q A α} {n k : ℕ} (h : Within x n) (hn : n ≤ k) : Within x k := by
  induction x generalizing n k with
  | pure => trivial
  | call q f ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases k with
      | zero => omega
      | succ k => exact fun a ↦ ih a (h a) (by omega)

theorem within_bind {x : Prog Q A α} {f : α → Prog Q A β} {n k : ℕ}
    (h : Within x n) (hf : ∀ a, Within (f a) k) : Within (x >>= f) (n + k) := by
  induction x generalizing n with
  | pure a => exact within_mono (hf a) (Nat.le_add_left k n)
  | call q g ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
      rw [Nat.succ_add]
      exact fun a ↦ ih a (h a)

theorem within_map {x : Prog Q A α} {n : ℕ} (h : Within x n) (f : α → β) : Within (f <$> x) n :=
  within_bind (k := 0) (f := fun a ↦ .pure (f a)) h fun _ ↦ trivial

theorem within_sequence {n : ℕ} (x : Fin n → Prog Q A α) {k : ℕ} (h : ∀ i, Within (x i) k) :
    Within (sequenceFin x) (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*k) k, sequenceFin]
    exact within_bind (h _) fun a ↦ within_bind (k := 0) (ih _ fun i ↦ h i.succ) fun _ ↦ trivial

theorem eval_sequence (φ : Q → A) {n : ℕ} (x : Fin n → Prog Q A α) :
    (sequenceFin x).eval φ = fun i ↦ (x i).eval φ := by
  induction n with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    rw [sequenceFin, Prog.eval_bind, Prog.eval_bind, Prog.eval_pure, ih]
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

end program

section signer

variable [Params] (P : PublicParameter) (data : PublicData)

def trialInput (index : Index) (l : Layer) (c : ℕ) : Input :=
  ⟨Selection.trial P l (treeIndexAt index l) (leafIndexAt index l)
    (data.keyMessage l (treeIndexAt index l) (leafIndexAt index l)) c,
    Or.inl ((Selection.trial_length P l _ _ (by rw [hashBytes_eq]; exact Qrom.Graph.keyMessage_length data l _ _) c).trans
      Selection.encLength_eq)⟩

def tryWord (index : Index) (l : Layer) : ℕ → ℕ → Calls (Option (Counter × Encoding))
  | 0, _ => .pure none
  | n+1, c => .call (trialInput P data index l c) fun y ↦
      match TargetSum.decodeOutput y with
      | some code => .pure (some (BitVec.ofNat counterBits c, code))
      | none => tryWord index l n (c+1)

def digestInput (m : Message) (b : Base) : Input :=
  ⟨digestAddr P data.root m b, Or.inr (by
    rw [digestAddr, messageDigestInput_length', hashBytes_eq])⟩

/-- The actual read sequence is the rejected prefix followed by the first hit, or all cells.
Retain its final answer so assembly never has to issue a duplicate digest read. -/
def search (m : Message) : List Base → Calls (List (Base × HashOutput))
  | [] => .pure []
  | b :: bs => .call (digestInput P data m b) fun y ↦
      if digestLands y then .pure [(b,y)] else ((b,y) :: ·) <$> search m bs

noncomputable def atLanded (table : HiddenGraph.Table) (w : ℕ) (cell : Base × HashOutput) :
    Calls (Option Signature) :=
  let d := truncateMessageDigest fun _ ↦ cell.2
  let i := digestIndex d
  (fun answers ↦ (allSome answers).map fun found ↦
    ⟨toRand cell.1, assembledFors data table i (digestLeaves d),
      layerSignatures data i found (assembledValues table i found)⟩) <$>
    sequenceFin (fun l ↦ tryWord P data i l w 0)

noncomputable def graphCalls (table : HiddenGraph.Table) (w L : ℕ) (b : Base) (m : Message) :
    Calls (Option Signature) := do
  let tr ← search P data m (window id b L)
  match accepted digestLands tr with
  | some cell => atLanded P data table w cell
  | none => return none

theorem within_search (m : Message) (bs : List Base) : Within (search P data m bs) bs.length := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    rw [search, List.length_cons, Within]
    intro y
    split
    · trivial
    · exact within_map ih _

theorem within_tryWord (i : Index) (l : Layer) (w c : ℕ) : Within (tryWord P data i l w c) w := by
  induction w generalizing c with
  | zero => trivial
  | succ n ih =>
    rw [tryWord, Within]
    intro y
    split
    · trivial
    · exact ih _

theorem within_graphCalls (table : HiddenGraph.Table) (w L : ℕ) (b : Base) (m : Message) :
    Within (graphCalls P data table w L b m) (L + numLayers * w) := by
  have hs := within_search P data m (window id b L)
  rw [show (window id b L).length = L by simp [window]] at hs
  unfold graphCalls
  refine within_bind hs fun tr ↦ ?_
  split
  · exact within_map (within_sequence _ fun l ↦ within_tryWord P data _ l w 0) _
  · trivial

variable (f : QueryImpl HashSpec Id)

abbrev answer (x : Input) : HashOutput := f x.val

theorem eval_search (m : Message) (bs : List Base) :
    (search P data m bs).eval (answer f) =
    grindR digestLands (fun b ↦ hashRead f (digestAddr P data.root m b)) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [search, Prog.eval, grindR]
    by_cases h : digestLands (hashRead f (digestAddr P data.root m b))
    · erw [ite_eq_left h, ite_eq_left h]
      rfl
    · erw [ite_eq_right h, ite_eq_right h, Prog.eval_map, ih]
      rfl

theorem eval_tryWord (i : Index) (l : Layer) (w c : ℕ) :
    (tryWord P data i l w c).eval (answer f) =
      Prefix.firstEncoding f P l (treeIndexAt i l) (leafIndexAt i l)
        (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) w c := by
  induction w generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [tryWord, Prog.eval, Prefix.firstEncoding, Selection.eval_encode]
    split
    · rename_i code h
      erw [h]
      rfl
    · rename_i h
      erw [h]
      exact ih _

theorem eval_atLanded (table : HiddenGraph.Table) (w : ℕ) (m : Message) (cell : Base × HashOutput)
    (hc : cell.2 = hashRead f (digestAddr P data.root m cell.1)) :
    (atLanded P data table w cell).eval (answer f) =
      assembledWith w f P data table m (toRand cell.1) := by
  have he : evalWithAnswerFn f (messageDigest P data.root m (toRand cell.1) :
      OracleComp HashSpec MessageDigest) = truncateMessageDigest (fun _ ↦ cell.2) := by
    rw [hc]
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
      eval_oracleHash, evalWithAnswerFn_pure, hashRead, digestAddr]
  simp only [atLanded, Prog.eval_map, eval_sequence, eval_tryWord, assembledWith, he, encodingsWith]

theorem eval_graphCalls (table : HiddenGraph.Table) (w L : ℕ) (b : Base) (m : Message) :
    (graphCalls P data table w L b m).eval (answer f) = graphSign w L f P data table b m := by
  rw [graphCalls, Prog.eval_bind, eval_search, graphSign, scanTranscript]
  cases h : accepted digestLands (grindR digestLands (fun b ↦ hashRead f
      (digestAddr P data.root m b)) (window id b L)) with
  | none => rfl
  | some cell =>
    obtain ⟨_, _, _, _, _, he⟩ := (accepted_grindR_eq_some_iff _ _ _ _).mp h
    exact eval_atLanded P data f table w m cell he

end signer

end leanSphincs.QuantumGame.StaticWave.GraphSigner
