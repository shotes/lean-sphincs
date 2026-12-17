module

public import Proof.Qrom.Assembly.JudgeWalk

@[expose] public section

/-! # From acceptance of a fresh forgery to the judge's event

`mem_badH_of_classes`: the four classes of a win at a function `f` consistent with the table values
`v`, with the verifier trace held at the values of `H`, put the register in `BadH`: a structural or
coverage target hit, a static encoding target hit off the static trial cells, or a held honest cell
of a hidden chain step or an unrevealed FORS secret, which is a label hit since such rows are never
installed (`hCh`, `hFl`).

`judge_mem_badH`: **a win of the judge's verdict read from the register**. The verifier runs on the
values `Gact` the register holds on its whole trace, at the public key of the private game at the
digest oracle `wired p P T v H`; the log is the signer's at that oracle. Under the register invariant
(hardwired cells are honest cells with their table values, installed rows are hardwired, off the
honest cells the trace reads `wired p P T v H`, installed chain cells lie at or above the static
selection's digit, installed FORS leaves are disclosed, the static trial cells read on the trace
carry no encoding target, the exemptions are signed pairs) the register is in `BadH`. No consistent
global function is assumed for the register: the verifier's own reads are classified top-down
against the labels (`verify_agree`) before the classical classification runs at `wired p P T v H`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment
  SignatureWitness leanSphincs.Quantum.Codec leanSphincs.Security.QuantumClassification
  Completeness HiddenBridge

section generic

variable [Params] [ShakeTable]

theorem eval_congr {α : Type} {f g : QueryImpl HashSpec Id} (oa : OracleComp HashSpec α)
    (h : ∀ x ∈ queriedInputs f oa, f x = g x) : evalWithAnswerFn g oa = evalWithAnswerFn f oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [queriedInputs_query_bind] at h
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      show evalWithAnswerFn g (liftM (HashSpec.query t)) = g t from simulateQ_spec_query g t,
      show evalWithAnswerFn f (liftM (HashSpec.query t)) = f t from simulateQ_spec_query f t,
      ← h t List.mem_cons_self]
    exact ih (f t) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

theorem queriedInputs_congr' {α : Type} {f g : QueryImpl HashSpec Id} (oa : OracleComp HashSpec α)
    (h : ∀ x ∈ queriedInputs f oa, f x = g x) : queriedInputs g oa = queriedInputs f oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [queriedInputs_query_bind] at h
    rw [queriedInputs_query_bind, queriedInputs_query_bind, ← h t List.mem_cons_self,
      ih (f t) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

variable (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed) (message : Message)
  (signature : Signature) (transcript : Transcript) (H : Address → DigestResponse)
  (v : Act → DigestResponse) (S : KeptDisclosures) (ex : Address → Prop) (sel : SelMem)
  (hard static : Address → Prop) {M : Type}

/-- **The four classes put the register in the judge's event.** -/
theorem mem_badH_of_classes
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (hcons : Consistent f pk.parameter seed (labels (surrogates pk.parameter seed) v))
    (hcell : ∀ t : Act, H (cell pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) (surrogates pk.parameter seed) t v) = v t)
    (s : RomReg Address DigestResponse M)
    (hheld : ∀ x ∈ trace f pk message signature, unionH s (address x) = some (H (address x)))
    (hsel : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex), KeyActive lay tree leaf →
      sel (lay, tree, leaf) = honestSel pk.parameter f (lay, tree, leaf)
        (keyMessageValue f pk.parameter seed (lay, tree, leaf)))
    (hex : ¬PairSigned transcript message signature.randomness →
      Landed (index f pk message signature) →
      ¬ex (address (messageDigestInput pk.parameter pk.root message signature.randomness)))
    (hdom : KeptDominates S (disclosed f pk transcript))
    (hcohit : ∀ x ∈ trace f pk message signature, static (address x) →
      H (address x) ∉ encTgt pk.parameter sel (address x))
    (hCh : ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
      (i : ChainIndex) (j : ChainStep),
      hard (cell pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) ⟨.chain lay tree leaf i j, hKA⟩ v) →
        ∃ pr, ReferenceChoice.selection f pk.parameter lay tree leaf
          (keyMessageValue f pk.parameter seed (lay, tree, leaf)) = some pr ∧ (pr.2 i).val ≤ j.val)
    (hFl : ∀ (idx : Index) (κ : FTree) (l : FLeaf),
      hard (cell pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) ⟨.fleaf idx κ l, trivial⟩ v) →
        l ∈ disclosed f pk transcript idx κ)
    (hcls :
      (∃ x ∈ trace f pk message signature, H (address x) ∈
        structTgt pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
          (surrogates pk.parameter seed) v (address x)) ∨
      (Landed (index f pk message signature) ∧ ∃ lay : Layer,
        ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay)
          (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
          (trace f pk message signature)) ∨
      (Landed (index f pk message signature) ∧ ∃ lay : Layer,
        Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay)
          (chosenWord f pk.parameter seed (index f pk message signature) lay)
          (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
            (keyLeaf (index f pk message signature) lay) seed)
          (trace f pk message signature)) ∨
      FreshCanonical f pk seed transcript message signature) :
    s ∈ BadH pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
      (surrogates pk.parameter seed) v pk.root S ex sel hard static := by
  set ots := otsSecrets f pk.parameter seed
  set fts := ftsSecrets f pk.parameter seed
  set sur := surrogates pk.parameter seed
  rcases hcls with ⟨x, hx, hmem⟩ | ⟨hland, lay, hmatch⟩ | ⟨hland, lay, i, step, hstep, hx⟩ | hfresh
  · exact mem_badH_of_struct (hheld x hx) hmem
  · let K := keyAt (index f pk message signature) lay
    obtain ⟨x, hx, hmem⟩ := encTgt_of_match pk.parameter f H hf sel K _
      (Quantum.Selection.keyMessageValue_length f pk.parameter seed K)
      (hsel _ _ _ ⟨index f pk message signature, hland, rfl, rfl⟩) _ hmatch
    by_cases hst : static (address x)
    · exact absurd hmem (hcohit x hx hst)
    · exact mem_badH_of_enc (hheld x hx) hst hmem
  · set idx := index f pk message signature
    have hKA : KeyActive lay (keyTree idx lay) (keyLeaf idx lay) := ⟨idx, hland, rfl, rfl⟩
    have hci := chain_input f pk.parameter seed (labels sur v) hcons lay (keyTree idx lay)
      (keyLeaf idx lay) hKA i step
    have hz : address (tweakableHashInput pk.parameter (.chain lay (keyTree idx lay) (keyLeaf idx lay)
        i step) (bytesLE hashBytes (Chain.honestChain f pk.parameter lay (keyTree idx lay)
          (keyLeaf idx lay) i (Completeness.otsSecret f pk.parameter lay (keyTree idx lay)
            (keyLeaf idx lay) seed i) step.val))) =
        cell pk.parameter ots fts sur ⟨.chain lay (keyTree idx lay) (keyLeaf idx lay) i step, hKA⟩ v := by
      rw [cell, input]
      exact congrArg address hci.symm
    by_cases hh : hard (cell pk.parameter ots fts sur
        ⟨.chain lay (keyTree idx lay) (keyLeaf idx lay) i step, hKA⟩ v)
    · exfalso
      obtain ⟨pr, hpr, hle⟩ := hCh lay _ _ hKA i step hh
      have hw : chosenWord f pk.parameter seed idx lay = pr.2 :=
        ReferenceChoice.word_of_some f pk.parameter lay _ _ _ pr.1 pr.2 hpr
      rw [hw] at hstep
      omega
    · refine mem_badH_of_lab (hheld _ hx) ⟨hz ▸ hh, _, hz, ?_⟩
      rw [hz, hcell]
  · obtain ⟨-, hsigned, hdig, hcov | ⟨i, κ, l, hl, hx⟩⟩ := hfresh
    · let x := messageDigestInput pk.parameter pk.root message signature.randomness
      have hlen : x.length = 3 * hashBytes + 60 :=
        Security.messageDigestInput_length' pk.parameter pk.root message signature.randomness
      have h18 := hashBytes_eq
      have hout : out (H (address x)) = f x := (hf x (by omega) (by omega)).symm
      have hview : outputView (out (H (address x))) =
          fullDigestView (verificationDigest f pk message signature) := by
        rw [hout, verificationDigest_eq]
        rfl
      obtain ⟨hland, hkept⟩ := covered_kept_of_dominates hdom hcov
      refine mem_badH_of_cov (hheld x hdig) ⟨message, signature.randomness, rfl⟩
        (hex hsigned hland) ⟨?_, ?_⟩
      · rw [hview]
        exact hland
      · rw [outputKept, hview]
        exact hkept
    · have hfi := fleaf_input f pk.parameter seed (labels sur v) i κ l
      have hz : address (tweakableHashInput pk.parameter (.forsLeaf i κ l)
          (bytesLE hashBytes (Completeness.forsSecretValue f pk.parameter i κ seed l))) =
          cell pk.parameter ots fts sur ⟨.fleaf i κ l, trivial⟩ v := by
        rw [cell, input]
        exact congrArg address hfi.symm
      by_cases hh : hard (cell pk.parameter ots fts sur ⟨.fleaf i κ l, trivial⟩ v)
      · exact absurd (hFl i κ l hh) hl
      · refine mem_badH_of_lab (hheld _ hx) ⟨hz ▸ hh, _, hz, ?_⟩
        rw [hz, hcell]

end generic

section wired

open Spec

variable (p : Profile)

theorem keysOf_root (f : QueryImpl HashSpec Id) (Tsh : HashInput → @ShakeOutput p.params) (s : Seed) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    (keysOf p f Tsh s).1.root = evalWithAnswerFn f (Seeded.treeRoot (keysOf p f Tsh s).1.parameter
      topLayer rootTree (decSeed s) : OracleComp HashSpec Digest) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Tsh⟩
  have hk : evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tsh⟩) (decSeed s)) = keysOf p f Tsh s :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tsh⟩)
      (Rpm.idHash f) (Rpm.idShake Tsh) (Rpm.tableEvalHom f Tsh) (decSeed s)
  have h2 := Completeness.eval_keygenFromSeed_honestKey f (decSeed s) _ (eval_deriveKeys f _) _ rfl
  rw [hk] at h2
  rw [h2]

/-- **A win of the judge's verdict read from the register is in the judge's event.** -/
theorem judge_mem_badH (P : Private.Word) (T : Private.Table) (R : Private.Bases)
    (v : @Act p.params → DigestResponse) (H Gact : Digests) (o : Output) {M : Type}
    (s : @RomReg Address DigestResponse M) (ex : Address → Prop) (sel : @SelMem p.params)
    (hard static : Address → Prop) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let G := wired p P T v H
    let fG := keccakFn G R
    let fA := keccakFn Gact R
    let pk := (keysOf p fG (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let tr := typedLog p fG (shakeFn p P T) Private.zeros (o.2.filter fun e ↦ e.2.isSome)
    let ots := otsSecrets fG pk.parameter seed
    let fts := ftsSecrets fG pk.parameter seed
    let sur := surrogates pk.parameter seed
    (∀ e ∈ o.2, e.2.isSome → e.2 = (Private.detached p (publicH G) P T R).sign e.1) →
    o.1.2.length = SIG → fresh o →
    evalWithAnswerFn fA (Concrete.verify pk m σ : OracleComp HashSpec Bool) = true →
    (∀ x ∈ trace fA pk m σ, unionH s (address x) = some (Gact (address x))) →
    (∀ z y, s.2.1.1 z = some y → ∃ t : Act, z = cell pk.parameter ots fts sur t v ∧ y = v t) →
    (∀ z, hard z → s.2.1.1 z ≠ none) →
    (∀ x ∈ trace fA pk m σ, (∀ t : Act, address x ≠ cell pk.parameter ots fts sur t v) →
      Gact (address x) = G (address x)) →
    (∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
      (i : ChainIndex) (j : ChainStep),
      hard (cell pk.parameter ots fts sur ⟨.chain lay tree leaf i j, hKA⟩ v) →
        ∃ pr, ReferenceChoice.selection fG pk.parameter lay tree leaf
          (keyMessageValue fG pk.parameter seed (lay, tree, leaf)) = some pr ∧ (pr.2 i).val ≤ j.val) →
    (∀ (idx : Index) (κ : FTree) (l : FLeaf),
      hard (cell pk.parameter ots fts sur ⟨.fleaf idx κ l, trivial⟩ v) → l ∈ disclosed fG pk tr idx κ) →
    (∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex), KeyActive lay tree leaf →
      sel (lay, tree, leaf) = honestSel pk.parameter fG (lay, tree, leaf)
        (keyMessageValue fG pk.parameter seed (lay, tree, leaf))) →
    (∀ x ∈ trace fA pk m σ, static (address x) →
      Gact (address x) ∉ encTgt pk.parameter sel (address x)) →
    (¬PairSigned tr m σ.randomness → Landed (index fG pk m σ) →
      ¬ex (address (messageDigestInput pk.parameter pk.root m σ.randomness))) →
    s ∈ BadH pk.parameter ots fts sur v pk.root (keptOf (disclosed fG pk tr)) ex sel hard static := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨shakeFn p P T⟩
  intro G fG fA pk seed m σ tr ots fts sur hlog hlen hfresh hacc hheld hI1 hhd hOff hCh hFl hsel
    hcohit hex
  have hfit : ∀ x ∈ trace fA pk m σ, x.length ≤ 842 ∧ x.length ≠ 112 :=
    fun x hx ↦ fit_of_mem_trace fA pk m σ hx
  have hcellG : ∀ t : Act, G (cell pk.parameter ots fts sur t v) = v t := agree_wired p H P T R v
  have hcons : Consistent fG pk.parameter seed (labels sur v) :=
    consistent_of_agree p G R pk.parameter seed (shakeFn p P T) sur v hcellG
  have hbound : BoundaryCorrect pk.parameter seed (labels sur v) :=
    boundaryCorrect_labels (P := pk.parameter) (seed := seed) (v := v)
  have hW : JWorld pk.parameter ots fts sur v hard (trace fA pk m σ) s fG G :=
    { hd := hhd
      hw := hI1
      cellG := hcellG
      offG := fun x hx y hnc hy ↦ by
        rw [hheld x hx] at hy
        cases hy
        exact hOff x hx hnc
      fG_eq := fun x hl h128 ↦ keccakFn_of_ne G R h128 }
  have hHeld : ∀ x ∈ trace fA pk m σ, Held (trace fA pk m σ) s fA x := fun x hx ↦
    ⟨hx, (hfit x hx).1, (hfit x hx).2, Gact (address x), hheld x hx,
      keccakFn_of_ne Gact R (hfit x hx).2⟩
  have hroot : pk.root = lbl sur v (rootPos topLayer rootTree) := by
    rw [keysOf_root p fG (shakeFn p P T) Private.zeros]
    have hr := tree_root_value fG pk.parameter seed (labels sur v) hcons hbound topLayer rootTree
      treeActive_rootTree
    rw [← hr, lbl, rootPos, tPos, dite_eq_left ⟨layerHeight_le _, Nat.two_pow_pos _⟩]
  have htreeK : ∀ (idx : Index) k (hk : k + 1 < numLayers),
      KeyActive (layerUp (k + 1)) (treeIndexAt idx (layerUp (k + 1))) (leafIndexAt idx (layerUp (k + 1))) →
      TreeActive (layerUp k) (treeIndexAt idx (layerUp k)) := fun idx k hk hKA ↦ by
    have h := treeActive_child _ _ _ hKA (by simp only [layerUp]; omega)
    rwa [Completeness.childTree_path_above idx _ (by simp only [layerUp]; omega),
      layerUp_succ_below hk] at h
  rcases verify_agree (root := pk.root) (S := keptOf (disclosed fG pk tr)) (ex := ex)
      (static := static) s fA fG G pk m σ hW hacc hroot (keyMessageValue fG pk.parameter seed)
      (Quantum.Selection.keyMessageValue_length fG pk.parameter seed) hsel hCh
      (fun _ ↦ by
        change canonicalMessage fG pk.parameter seed _ (layerUp 0) = _
        rw [canonicalMessage_bottom]
        exact congrArg rootPayload (fors_key_value fG pk.parameter seed (labels sur v) hcons _).symm)
      (fun k hk hKA ↦ by
        change canonicalMessage fG pk.parameter seed _ (layerUp (k + 1)) = _
        rw [canonicalMessage_succ fG pk.parameter seed _ k hk]
        refine congrArg rootPayload ?_
        rw [← tree_root_value fG pk.parameter seed (labels sur v) hcons hbound _ _ (htreeK _ k hk hKA),
          lbl, rootPos, tPos, dite_eq_left ⟨layerHeight_le _, Nat.two_pow_pos _⟩])
      (fun x hx hst y hy ↦ by
        rw [hheld x hx] at hy
        cases hy
        exact hcohit x hx hst)
      hHeld with hbad | hagree
  · exact hbad
  -- the verifier's run at the register is its run at `wired p P T v H`
  have htr : trace fG pk m σ = trace fA pk m σ := queriedInputs_congr' _ hagree
  have hacc' : evalWithAnswerFn fG (Concrete.verify pk m σ : OracleComp HashSpec Bool) = true :=
    (eval_congr _ hagree).trans hacc
  have hGA : ∀ x ∈ trace fA pk m σ, Gact (address x) = G (address x) := fun x hx ↦ by
    have h1 : keccakFn Gact R x = keccakFn G R x := hagree x hx
    rw [keccakFn_of_ne Gact R (hfit x hx).2, keccakFn_of_ne G R (hfit x hx).2] at h1
    exact out_injective h1
  set o' : Output := (o.1, o.2.filter fun e ↦ e.2.isSome) with ho'
  have hlog' : ∀ e ∈ o'.2, e.2 = (Private.detached p (publicH G) P T R).sign e.1 := fun e he ↦ by
    obtain ⟨he, hs⟩ := List.mem_filter.mp he
    exact hlog e he (by simpa using hs)
  have hfresh' : fresh o' := fun h ↦ hfresh (List.mem_filter.mp h).1
  have hw : wins (Private.detached p (publicH G) P T R) o' := by
    refine ⟨?_, hfresh'⟩
    show (honest p Private.zeros _).verify o.1 = true
    rw [honest_verify (hashesAgree_detached p G P T R) Private.zeros o.1, decide_eq_true hlen,
      Bool.true_and]
    have hv := @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _
      (@shakeTableCall _ ⟨shakeFn p P T⟩) (Rpm.idHash fG) (Rpm.idShake (shakeFn p P T))
      (Rpm.tableEvalHom fG (shakeFn p P T)) pk m σ
    exact hv.symm.trans hacc'
  have hdom : KeptDominates (keptOf (disclosed fG pk tr)) (disclosed fG pk tr) :=
    keptDominates_keptOf fun i κ l hl ↦
      landed_of_mem_disclosed fG _ tr (realizable_typedLog p fG P T o'.2) hl
  refine mem_badH_of_classes fG pk seed m σ tr G v _ ex sel hard static
    (fun x _ hx ↦ keccakFn_of_ne G R hx) hcons hcellG s (fun x hx ↦ ?_) hsel hex hdom
    (fun x hx hst ↦ ?_) hCh hFl (win_classes_wired p H P T R v o' hlog' hw)
  · rw [htr] at hx
    rw [hheld x hx, hGA x hx]
  · rw [htr] at hx
    rw [← hGA x hx]
    exact hcohit x hx hst

end wired

end leanSphincs.QuantumGame.Qrom.Assembly

end
