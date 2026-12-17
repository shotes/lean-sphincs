module

public import Proof.Qrom.Assembly.SelectionRunner

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly.Selector

open Private Stopped QuantumBridge Security Security.Graph Security.PrunedGraph SignatureWitness
  Security.QuantumClassification TargetAssignment Concrete Completeness Graph GraphView
  StaticWave.GraphSigner Qrpm.Core leanSphincs.Quantum.Fibers

variable [Params] (P : PublicParameter) (H : Digests)

/-- Pointwise effect of a whole traversal whose elementary steps install a fixed value
when the given key is encountered. No disjointness assumption on the keys is needed. -/
theorem traverse {n : ℕ} {α : Type} (x : Fin n → Calls α) (K : OtsKey) (d : Option (Address × Digest))
    (hit : Fin n → Prop) [DecidablePred hit] (s : SelMem)
    (hs : s K = none ∨ s K = d)
    (hx : ∀ i s', follow P H (x i) s' K = if hit i ∧ s' K = none then d else s' K) :
    follow P H (sequenceFin x) s K = if ∃ i, hit i then d else s K := by
  induction n generalizing s with
  | zero => simp [sequenceFin]; rfl
  | succ n ih =>
    rw [sequenceFin, follow_bind, follow_bind]
    change follow P H (sequenceFin fun i : Fin n ↦ x i.succ) (follow P H (x 0) s) K = _
    have h0 : follow P H (x 0) s K = if hit 0 then d else s K := by
      rw [hx]
      split_ifs <;> grind
    have hs' : follow P H (x 0) s K = none ∨ follow P H (x 0) s K = d := by
      rw [h0]; split
      · exact .inr rfl
      · exact hs
    rw [ih _ (fun i ↦ hit i.succ) _ hs' (fun i ↦ hx i.succ), h0]
    simp only [Fin.exists_fin_succ]
    split_ifs <;> tauto

variable [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed) (data : PublicData)
  (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
  (hd : DataCorrect f P seed data) (hg : leanSphincs.Quantum.Selection.WotsGood f P seed)

include hf in
theorem value_eq : value H = answer f := by
  funext x
  have := x.property
  exact (hf _ (by omega) (by omega)).symm

private theorem assembled_success (table : HiddenGraph.Table) (cell : Base × HashOutput)
    (m : Message) (he : cell.2 = hashRead f (digestAddr P data.root m cell.1))
    (a : Layer → Option (Counter × Encoding)) (ha : ∀ l, (a l).isSome) :
    ∃ σ : Signature, (allSome a).map (fun found ↦
      ⟨toRand cell.1, assembledFors data table (blockIndex cell.2)
        (digestLeaves (truncateMessageDigest fun _ ↦ cell.2)),
        layerSignatures data (blockIndex cell.2) found
          (assembledValues table (blockIndex cell.2) found)⟩) = some σ ∧
      index f ⟨data.root, P⟩ m σ = blockIndex cell.2 := by
  rw [allSome, dite_eq_left ha, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  rw [index, verificationDigest_eq, he]
  rfl

include hf hd hg

/-- An accepted randomizer always produces a response on the good counter table. -/
theorem response (table : HiddenGraph.Table) (cell : Base × HashOutput) (m : Message)
    (hl : digestLands cell.2 = true) (he : cell.2 = hashRead f (digestAddr P data.root m cell.1)) :
    ∃ σ, (atLanded P data table (2^19) cell).eval (value H) = some σ ∧
      index f ⟨data.root, P⟩ m σ = blockIndex cell.2 := by
  have hi : Landed (blockIndex cell.2) := of_decide_eq_true hl
  have ha (l : Layer) : (Prefix.firstEncoding f P l (treeIndexAt (blockIndex cell.2) l)
      (leafIndexAt (blockIndex cell.2) l) (data.keyMessage l (treeIndexAt (blockIndex cell.2) l)
        (leafIndexAt (blockIndex cell.2) l)) (2^19) 0).isSome := by
    rw [hd.keyMessage _ _ _ ⟨_, hi, rfl, rfl⟩]
    exact hg _ hi l
  have hw (l : Layer) : ((tryWord P data (blockIndex cell.2) l (2^19) 0).eval (value H)).isSome := by
    rw [value_eq H f hf, eval_tryWord]
    exact ha l
  rw [atLanded, Prog.eval_map, eval_sequence, digestIndex_truncate]
  exact assembled_success P f data table cell m he _ hw

omit hf hd hg in
theorem signedCons (pk : PublicKey) (tr : Transcript) (m : Message) (o : Option Signature)
    (K : OtsKey) :
    signedSel f pk seed ((m,o) :: tr) K =
      open Classical in
      if ∃ σ, o = some σ ∧ ∃ l, keyAt (index f pk m σ) l = K
      then honestSel pk.parameter f K (keyMessageValue f pk.parameter seed K)
      else signedSel f pk seed tr K := by
  unfold signedSel
  split
  · rename_i hx
    obtain ⟨e, he, hx⟩ := hx
    rcases List.mem_cons.mp he with he | he
    · subst e; rw [ite_eq_left hx]
    · split
      · rfl
      · rw [ite_eq_left ⟨e, he, hx⟩]
  · rename_i hx
    rw [ite_eq_right (fun h ↦ hx ⟨_, List.mem_cons_self, h⟩),
      ite_eq_right (fun ⟨e, he, h⟩ ↦ hx ⟨e, List.mem_cons_of_mem _ he, h⟩)]

/-- The actual memory computed by the read ports is `signedSel`, not a superset.
In particular neither an exhausted scan nor a repeated request marks a new key. -/
theorem log_step (table : HiddenGraph.Table) (L : ℕ) (b : Base) (m : Message) (tr : Transcript) :
    let pk : PublicKey := ⟨data.root, P⟩
    let x := graphCalls P data table (2^19) L b m
    follow P H x (signedSel f pk seed tr) = signedSel f pk seed ((m, x.eval (value H)) :: tr) := by
  let pk : PublicKey := ⟨data.root, P⟩
  let s := signedSel f pk seed tr
  dsimp only
  rw [graphCalls, follow_bind, follow_search, Prog.eval_bind, value_eq H f hf, eval_search]
  cases h : accepted digestLands (grindR digestLands (fun b ↦ hashRead f
      (digestAddr P data.root m b)) (window id b L)) with
  | none =>
    change s = signedSel f pk seed ((m, none) :: tr)
    funext K
    rw [signedCons, ite_eq_right (fun ⟨_, h, _⟩ ↦ (Option.some_ne_none _) h.symm)]
  | some cell =>
    have hh := (accepted_mem_hit digestLands h).2
    obtain ⟨_, _, _, _, _, he⟩ := (accepted_grindR_eq_some_iff _ _ _ _).mp h
    obtain ⟨σ, hσ, hi⟩ := response P H f seed data hf hd hg table cell m hh he
    rw [value_eq H f hf] at hσ
    change follow P H (atLanded P data table (2^19) cell) s = signedSel f pk seed
      ((m, (atLanded P data table (2^19) cell).eval (answer f)) :: tr)
    rw [hσ, atLanded, follow_map, digestIndex_truncate]
    funext K
    rw [traverse P H _ K (honestSel P f K (keyMessageValue f P seed K))
      (fun l ↦ K = keyAt (blockIndex cell.2) l) s (selSound_signedSel f pk seed tr K)
      (fun l s' ↦ word_effect P H f seed data hf hd hg (of_decide_eq_true hh) l s' K)]
    change index f pk m σ = _ at hi
    rw [signedCons]
    have heq : (∃ sig, some σ = some sig ∧ ∃ l, keyAt (index f pk m sig) l = K) ↔
        ∃ l, K = keyAt (blockIndex cell.2) l := by
      simp only [Option.some.injEq, exists_eq_left', hi, eq_comm (a := K)]
    exact if_congr heq.symm rfl rfl

end leanSphincs.QuantumGame.Qrom.Assembly.Selector
