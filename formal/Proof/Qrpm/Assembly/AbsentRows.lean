module

public import Proof.Qrpm.Assembly.BookJudge
public import Proof.Qrpm.Assembly.DeploySafe
public import Proof.Qrpm.Assembly.ShadowWorld
public import Proof.Qrpm.Assembly.ShadowGraph
public import Proof.Qrpm.Assembly.Install

@[expose] public section

/-!
# The hardwired register misses the hidden rows

For a safe hardwired register `W` of the journal's installed batches (`Deploy.SafeW`: an `h` cell
at a round capacity is hardwired only if the round's position is a row of an installed batch), a
prepared world, the static rows held by `D₀` and a journal fitting the log:

* `chosenWord_page`: the word of a page's batch at a layer is the chosen word of every index
  sharing that layer's key;
* `absent_chain`: the chain steps below the chosen word of a landed index are rows of no
  installed batch, so `W` misses their last capacity (`RowsMissing`);
* `absent_fleaf`: a FORS leaf the transcript of the successful entries does not disclose is a row
  of no installed batch, so `W` misses it;
* `noContact_static`: the static trial rows are off the frozen rows, so overlaying them keeps no
  contact.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit Security.QuantumClassification SignatureWitness Security.PrunedGraph
  GraphRuntime.Staged
open OracleComp OracleSpec

variable {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word} {T : Table} {y : @Round p.params → X}
  {f : JointKey} {k k' : X → Z} {h : Z → X} {D₀ : DbReg X Z}

/-- **The static trial rows keep no contact**: they are off the frozen rows (`StaticOK`). -/
theorem noContact_static {W D : DbReg X Z} (hok : FixedTrial.StaticOK π p P T y f k k' h)
    (hc : letI := p.params; Shadow.NoContact (frozen (material p P T) π y f) W D) :
    letI := p.params
    Shadow.NoContact (frozen (material p P T) π y f) W
      (hwView (SkeletonMixed.static (material p P T) y π k k' h) D) := by
  let _ := p.params
  obtain ⟨h1, h2, h3, -⟩ := hok
  refine ⟨fun z hw hF ↦ ?_, fun x hw hF ↦ ?_, fun x hw hF ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (Joint.frozen_h_isSome _ π y f z).1 (Option.ne_none_iff_isSome.1 hF)
    have hA : (SkeletonMixed.static (material p P T) y π k k' h).1 z = none := by
      refine ite_eq_right fun hm ↦ ?_
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hm
      exact h3 ⟨q, hq, r, e.trans hr.symm⟩
    simp only [hwView, hA, hc.1 z hw hF, Option.or_none]
  · obtain ⟨r, hr⟩ := (Joint.frozen_k_isSome _ π y f x).1 (Option.ne_none_iff_isSome.1 hF)
    have hA : (SkeletonMixed.static (material p P T) y π k k' h).2.1 x = none := by
      refine ite_eq_right fun hm ↦ ?_
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hm
      exact h1 ⟨q, hq, r, hr.trans e.symm⟩
    simp only [hwView, hA, hc.2.1 x hw hF, Option.or_none]
  · obtain ⟨r, hr⟩ := (Joint.frozen_k'_isSome _ π y f x).1 (Option.ne_none_iff_isSome.1 hF)
    have hA : (SkeletonMixed.static (material p P T) y π k k' h).2.2 x = none := by
      refine ite_eq_right fun hm ↦ ?_
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hm
      exact h2 ⟨q, hq, r, e.trans hr.symm⟩
    simp only [hwView, hA, hc.2.2 x hw hF, Option.or_none]

/-- **The word of a page's batch is the chosen word** at every index sharing its key. -/
theorem chosenWord_page (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) (R : Bases) {r : @Page p.params}
    (hv : valid π p P T y (h, k, k') r) {a : Cell} {fnd : @Found p.params}
    (hb : letI := p.params; r.batch = some (a, fnd)) {idx : @Index p.params}
    {lay : @Layer p.params} (ht : letI := p.params; treeIndexAt (ix a) lay = keyTree idx lay)
    (hl : letI := p.params; leafIndexAt (ix a) lay = keyLeaf idx lay) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    chosenWord (keyF π (total π p P T y f D₀) R) (pkF π p P T (total π p P T y f D₀) R).parameter
      Wots.privSeed idx lay = (fnd lay).2 := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  obtain ⟨hp, -⟩ := pk_spec hf (D₀ := D₀) R
  have hland := landed_page hv hb
  have hd := dataCorrect_material p P T π y hf (DbReg.toDbs D₀).fill R
  have hact : KeyActive lay (treeIndexAt (ix a) lay) (leafIndexAt (ix a) lay) :=
    ⟨ix a, hland, rfl, rfl⟩
  have hm : keyMessageValue (keyF π (total π p P T y f D₀) R) (material p P T).P Wots.privSeed
      (lay, treeIndexAt (ix a) lay, leafIndexAt (ix a) lay) =
      (data p P T y).keyMessage lay (treeIndexAt (ix a) lay) (leafIndexAt (ix a) lay) :=
    (hd.keyMessage _ _ _ hact).symm
  have hcom : Committed (material p P T).P (data p P T y) (keyF π (total π p P T y f D₀) R) :=
    (committed_congr _ _ (agree_withBases hD hok R)).2 hok.2.2.2.2.2.1
  have hsel : selection (material p P T).P (data p P T y) (FixedTrial.keccakAt π k k' h) (ix a)
      lay = some (fnd lay) := by
    have he := hv.2 a fnd hb
    unfold encodingsWith Completeness.allSome at he
    split at he
    · rw [← Option.some.inj he]
      exact (Option.some_get _).symm
    · cases he
  have hw : ReferenceChoice.selection (keyF π (total π p P T y f D₀) R) (material p P T).P lay
      (treeIndexAt (ix a) lay) (leafIndexAt (ix a) lay)
      (keyMessageValue (keyF π (total π p P T y f D₀) R) (material p P T).P Wots.privSeed
        (lay, treeIndexAt (ix a) lay, leafIndexAt (ix a) lay)) = some (fnd lay) := by
    rw [hm]
    unfold ReferenceChoice.selection
    rw [hcom.firstEncoding_limit hland lay,
      selection_congr _ _ (agree_withBases hD hok R) hland lay]
    exact hsel
  rw [hp]
  show ReferenceChoice.word _ _ lay (keyTree idx lay) (keyLeaf idx lay)
    (keyMessageValue _ _ _ (lay, keyTree idx lay, keyLeaf idx lay)) = _
  rw [← ht, ← hl]
  exact ReferenceChoice.word_of_some _ _ _ _ _ _ _ _ hw

/-- **The hidden chain steps of a landed index are missed**: below the chosen word, they are rows
of no installed batch, so the safe register misses their last capacity. -/
theorem absent_chain (hP : GraphRuntime.Staged.Pruning.Prepared π p P T y f (h, k, k'))
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (R : Bases) {j : @Journal p.params} {l : Log} {mo : Cut.Memo}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y (h, k, k')) (reply p P T y) j l mo)
    {W : Hw X Z}
    (hW : letI := p.params; GraphRuntime.Staged.Pruning.Deploy.SafeW π p P T y f j.batches W) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    ∀ idx : Index, Landed idx → ∀ (lay : Layer) (chain : ChainIndex) (step : ChainStep),
      step.val < (chosenWord (keyF π (total π p P T y f D₀) R)
        (pkF π p P T (total π p P T y f D₀) R).parameter Wots.privSeed idx lay chain).val →
      Shadow.RowsMissing (material p P T) π y f W
        (.chain lay (keyTree idx lay) (keyLeaf idx lay) chain step) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  intro idx hidx lay chain step hstep
  refine .inr (by_contra fun hne ↦ ?_)
  obtain ⟨g, hg, hs⟩ := hW.2.2 _ hne
  have hs' : Position.chain lay (keyTree idx lay) (keyLeaf idx lay) chain step ∈ pathRows g := hs
  rcases mem_pathRows.1 hs' with hiss | ⟨-, hact, -⟩
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
      cases hb : r.batch with
      | none =>
        rw [hb] at hiss
        simp only [issued, internal] at hiss
      | some af =>
        obtain ⟨a, fnd⟩ := af
        rw [hb] at hiss
        obtain ⟨ht, hl, hle⟩ := hiss
        rw [chosenWord_page hP.cap hD hP.ok R (hfit.pages r hr) hb ht.symm hl.symm] at hstep
        omega
    · rw [List.mem_singleton] at hg
      subst hg
      simp only [issued, internal] at hiss
  · exact hact (show KeyActive lay (keyTree idx lay) (keyLeaf idx lay) from ⟨idx, hidx, rfl, rfl⟩)

/-- **The undisclosed FORS leaves are missed**: a leaf the transcript of the successful entries
does not disclose is a row of no installed batch, so the safe register misses its capacity. -/
theorem absent_fleaf (hP : GraphRuntime.Staged.Pruning.Prepared π p P T y f (h, k, k'))
    (R : Bases) {j : @Journal p.params} {l : Log} {mo : Cut.Memo}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y (h, k, k')) (reply p P T y) j l mo)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports π p P T y (total π p P T y f D₀) r)
    {W : Hw X Z}
    (hW : letI := p.params; GraphRuntime.Staged.Pruning.Deploy.SafeW π p P T y f j.batches W) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    ∀ (i : Index) (κ : FTree) (lf : FLeaf),
      lf ∉ disclosed (keyF π (total π p P T y f D₀) R) (pkF π p P T (total π p P T y f D₀) R)
        (trB p (l.filter fun e ↦ e.2.isSome)) i κ →
      Shadow.RowsMissing (material p P T) π y f W (.fleaf i κ lf) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  intro i κ lf hnot
  refine .inr (by_contra fun hne ↦ ?_)
  obtain ⟨g, hg, hs⟩ := hW.2.2 _ hne
  have hs' : Position.fleaf i κ lf ∈ pathRows g := hs
  rcases mem_pathRows.1 hs' with hiss | ⟨-, -, hk⟩
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
      cases hb : r.batch with
      | none =>
        rw [hb] at hiss
        simp only [issued, internal] at hiss
      | some af =>
        obtain ⟨a, fnd⟩ := af
        rw [hb] at hiss
        obtain ⟨rfl, rfl⟩ := hiss
        apply hnot
        have hd := verify_page hP.cap hrep (R := R) hr (hfit.pages r hr) hb
        have hrp : reply p P T y r =
            some (encSignature (assemble (data p P T y) (coords p P T y) a fnd)) := by
          unfold reply
          rw [hb]
          rfl
        classical
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (decMessage r.msg, some (assemble (data p P T y) (coords p P T y) a fnd)), ?_,
          assemble (data p P T y) (coords p P T y) a fnd, rfl, ?_, ?_⟩
        · refine List.mem_map.2 ⟨(r.msg, reply p P T y r),
            List.mem_filter.2 ⟨hfit.listed r hr, by rw [hrp]; rfl⟩, ?_⟩
          rw [hrp]
          simp only [Option.map_some, leanSphincs.Quantum.Codec.decSignature_encSignature]
        · change digestIndex (verificationDigest _ _ _ _) = _
          rw [hd]
          rfl
        · rw [hd]
          rfl
    · rw [List.mem_singleton] at hg
      subst hg
      simp only [issued, internal] at hiss
  · exact hk trivial

end leanSphincs.QuantumGame.Qrpm.Book

end
