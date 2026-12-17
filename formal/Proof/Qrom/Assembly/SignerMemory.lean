module

public import Proof.Qrom.Assembly.SelectionLog
public import Proof.Qrom.Assembly.LogHit

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly.Selector

open Private Stopped QuantumBridge Security Security.Graph Security.PrunedGraph SignatureWitness
  Security.QuantumClassification TargetAssignment Concrete Completeness Graph GraphView
  StaticWave.GraphSigner Qrpm.Core leanSphincs.Quantum.Fibers
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom

variable [Params] (P : PublicParameter) (H : Digests) {α β : Type}

abbrev Memory := Finset Address × SelMem

/-- The digest branch of the update is independent of the history of failed trials. -/
noncomputable def mark (x : Input) (d : Finset Address) (o : Option DigestResponse) : Finset Address :=
  if x.val.length = 120 ∧ o.any (fun y ↦ digestLands (out y)) then insert (address x.val) d else d

noncomputable def exempt : Calls α → Finset Address → Finset Address
  | .pure _, d => d
  | .call x k, d => exempt (k (value H x)) (mark x d (some (H (address x.val))))

theorem exempt_bind (x : Calls α) (k : α → Calls β) (d : Finset Address) :
    exempt H (x >>= k) d = exempt H (k (x.eval (value H))) (exempt H x d) := by
  induction x generalizing d with
  | pure => rfl
  | call q g ih => exact ih (value H q) _

theorem exempt_map (x : Calls α) (k : α → β) (d : Finset Address) :
    exempt H (k <$> x) d = exempt H x d := exempt_bind H x (fun a ↦ .pure (k a)) d

variable (data : PublicData)

theorem exempt_word (i : Index) (l : Layer) (n c : ℕ) (d : Finset Address) :
    exempt H (tryWord P data i l n c) d = d := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hx : (trialInput P data i l c).val.length = 66 := by
      exact (leanSphincs.Quantum.Selection.trial_length P l _ _
        (by rw [hashBytes_eq]; exact Qrom.Graph.keyMessage_length data l _ _) c).trans
          leanSphincs.Quantum.Selection.encLength_eq
    rw [tryWord, exempt, mark, ite_eq_right (fun h ↦ by have := h.1; omega)]
    split
    · rfl
    · exact ih _

theorem exempt_seq {n : ℕ} (x : Fin n → Calls α) (d : Finset Address)
    (h : ∀ j, exempt H (x j) d = d) : exempt H (sequenceFin x) d = d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sequenceFin, exempt_bind, exempt_bind, h]
    exact ih _ (fun j ↦ h j.succ)

theorem exempt_atLanded (table : HiddenGraph.Table) (w : ℕ) (a : Base × HashOutput)
    (d : Finset Address) : exempt H (atLanded P data table w a) d = d := by
  rw [atLanded, exempt_map]
  exact exempt_seq H _ _ fun _ ↦ exempt_word P H data ..

theorem exempt_search (m : Message) (bs : List Base) (d : Finset Address) :
    exempt H (search P data m bs) d =
      (accepted digestLands ((search P data m bs).eval (value H))).elim d fun a ↦
        insert (address (digestAddr P data.root m a.1)) d := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hd : (digestInput P data m b).val.length = 120 := by
      change (messageDigestInput P data.root m (toRand b)).length = _
      rw [messageDigestInput_length', hashBytes_eq]
    rw [search, exempt, Prog.eval, mark, hd, Option.any_some]
    by_cases h : digestLands (value H (digestInput P data m b)) = true
    · rw [ite_eq_left h, ite_eq_left ⟨rfl, h⟩, Prog.eval, accepted, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun hx ↦ h hx.2), Prog.eval_map, accepted,
        ite_eq_right h, exempt_map, ih]

theorem randomness {table : HiddenGraph.Table} {w : ℕ} {a : Base × HashOutput} {σ : Signature}
    (h : (atLanded P data table w a).eval (value H) = some σ) : σ.randomness = toRand a.1 := by
  rw [atLanded, Prog.eval_map] at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

noncomputable def step (x : Input) (s : Memory) (o : Option DigestResponse) : Memory :=
  (mark x s.1 o, update P x s.2 o)

noncomputable def query (B : QReg) (x : Input) : QComp (Rd Memory) B B HashOutput :=
  (readCall (.readH (address x.val) (step P x)) B).map fun r ↦ out (r.1.getD 0)

theorem reads_update (t : SpongeKeys DigestResponse Address) (W₀ W : Hw DigestResponse Address)
    (s₀ : Memory) (B : QReg) (x : Calls α) (s : Memory) :
    let G := (overwrite W t).1
    ReadsFrom t W₀ s₀ W s (exempt G x s.1, follow P G x s.2)
      (compile (query P B) x) (x.eval (value G)) := by
  induction x generalizing s with
  | pure a => exact readsFrom_pure s a
  | call q k ih =>
    have hc := readsFrom_readCall (t := t) (W₀ := W₀) (W := W) (m₀ := s₀) s
      (.readH (address q.val) (step P q)) B
    exact (hc.map (fun r ↦ out (r.1.getD 0))).bind (ih _ _)

variable [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
  (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
  (hd : DataCorrect f P seed data) (hg : leanSphincs.Quantum.Selection.WotsGood f P seed)
include hf hd hg in
theorem exempt_step (table : HiddenGraph.Table) (L : ℕ) (b : Base) (m : Message) (tr : Transcript) :
    let x := graphCalls P data table (2^19) L b m
    exempt H x (returned P data.root tr) = returned P data.root ((m, x.eval (value H)) :: tr) := by
  dsimp only
  rw [graphCalls, exempt_bind, exempt_search, Prog.eval_bind]
  cases h : accepted digestLands ((search P data m (window id b L)).eval (value H)) with
  | none => rfl
  | some cell =>
    have hh := (accepted_mem_hit digestLands h).2
    rw [value_eq H f hf, eval_search] at h
    obtain ⟨_, _, _, _, _, he⟩ := (accepted_grindR_eq_some_iff _ _ _ _).mp h
    obtain ⟨σ, hσ, _⟩ := response P H f seed data hf hd hg table cell m hh he
    change exempt H (atLanded P data table (2^19) cell) _ = returned P data.root
      ((m, (atLanded P data table (2^19) cell).eval (value H)) :: tr)
    rw [exempt_atLanded, hσ]
    simp only [returned, List.filterMap_cons, Option.map_some, randomness P H data hσ,
      List.toFinset_cons]
    rfl

/-- The exact memory demanded by `verified_log_hit` after another request, for any starting
log. The oracle is fixed but arbitrary; `B` can be entangled with the rest of the experiment. -/
theorem reads_log (t : SpongeKeys DigestResponse Address) (W₀ W : Hw DigestResponse Address)
    (s₀ : Memory) (B : QReg) (table : HiddenGraph.Table) (L : ℕ) (b : Base) (m : Message)
    (tr : Transcript) (ht : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 →
      f x = out ((overwrite W t).1 (address x))) (hc : DataCorrect f P seed data)
    (hw : leanSphincs.Quantum.Selection.WotsGood f P seed) :
    let x := graphCalls P data table (2^19) L b m
    let pk : PublicKey := ⟨data.root, P⟩
    let mem := fun log ↦ (returned P data.root log, signedSel f pk seed log)
    let a := (x.eval (value (overwrite W t).1))
    ReadsFrom t W₀ s₀ W (mem tr) (mem ((m,a) :: tr)) (compile (query P B) x) a := by
  intro x pk mem a
  have h := reads_update P t W₀ W s₀ B x (mem tr)
  dsimp only [x, mem, pk] at h
  rw [exempt_step P _ data f seed ht hc hw, log_step P _ f seed data ht hc hw] at h
  exact h

end leanSphincs.QuantumGame.Qrom.Assembly.Selector
