module

public import Proof.Qrpm.Assembly.JudgeCasesBook
public import Proof.Qrpm.Assembly.AbsentRows
public import Proof.Qrpm.Assembly.TraceShape
public import Proof.Qrpm.Assembly.ShadowResidual
public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.BookCalls
public import Proof.Qrom.Assembly.JudgeLeaf

@[expose] public section

/-!
# The terminal judge leaf of the QRPM journal

* `judge_heldD`: the judge is held for the decompressed leaf predicate `LeafGoodD`, given the
  inclusion of every register whose view holds an accepting log of a fresh forgery, the log also
  held by a decompressed register of `I` without empty cell.
* `leaf_held_of`: on a prepared world without surrogate coordinate hit, for a journal fitting the
  output's log and saved with the calls `L`, the judge is held for the event `B ∪ contactJ` of any
  `B` holding every positive shadow hit (`ShadowHit`) of the ledger's register and targets, with
  the invariant `SafeW` of the installed batches and the decompressed invariant `leafI` (installed
  rows safe, the static trial rows held, the saved calls held). `leaf_held` is its instance at
  `B = Book.bad π p P T y f t j j.seen`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
open Qrom.Assembly.JudgeLeaf (LeafGoodD)
open OracleSpec
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Private.Word) (T : Private.Table) (y : @Round p.params → X) (f : JointKey) (o : Output)

/-- **The judge is held** for the decompressed leaf predicate. -/
theorem judge_heldD (B : Set (Store p M))
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop) (I : Store p M → Prop)
    (hIncl : ∀ L : QueryLog (spongeOSpec X Z),
      (∃ s₀ : Store p M, I s₀ ∧ NoBotDb s₀.1 ∧ DbReg.Agrees L (hwView s₀.2.1 s₀.1)) →
      (∀ V : DbReg X Z, DbReg.Agrees L V →
        Judge.heldEval π V (verifyProg P T (judgeKey p P y) o.1) = some true) →
      fresh o → ∀ s : Store p M, Inv s.2 → DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Paths.Joint.Coord p.params) M)
      (LeafGoodD B Inv I Won 920 920 920)
      (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_tag (world p T y f) π U keepMark (fun _ _ _ _ ↦ rfl)
    (verifyProg P T (P.toList ++ rootBytes p y) o.1) _ 920 []
    (GraphCost.within_verifyProg P T _ o.1) fun _ _ ↦ rfl).mono fun L r ⟨h1, h2, h3, h4⟩ ↦ ?_)
  intro hw
  simp only [readCount, List.countP_nil, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3, fun hex s hs hag ↦
    hIncl L hex (fun V hV ↦ (h4 V hV).trans (congrArg some hw.1)) hw.2 s hs hag⟩

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  Concrete SignatureWitness
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open Paths GraphTarget GraphLabels GraphSurrogate Shadow Core MixedTarget FixedTrial
  Qrom.Assembly.Commit leanSphincs.Quantum.Selection GraphRuntime.Staged.Pruning
open Qrom.Assembly.JudgeLeaf (LeafGoodD)
open Judge (Held)
open _root_.Quantum.Xmss.Assembly (recSpec)
open OracleSpec Spec

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Private.Word) (T : Private.Table) (y : @Round p.params → X) (f : JointKey) (o : Output)

/-- The decompressed invariant of the leaf: the installed rows are safe, the static trial rows of
`t` are held, and the saved calls `L` are held. -/
def leafI (t : SpongeKeys X Z) (j : @StaticWave.Journal p.params) (L : List Trial.Call)
    (s : Store p M) : Prop :=
  letI := p.params
  Deploy.SafeW π p P T y f j.batches s.2.1 ∧
    s ∈ StaticWave.Triple.secSet3 (Finset (@Paths.Joint.Coord p.params) × M)
      (DeployTrial.reg π p P T y t) t ∧
    s ∈ Trial.PageD π L

variable {π p P T y f}

/-- The static trial rows held by the registry sector. -/
theorem sub_static_of_sec {t : SpongeKeys X Z} {D₀ : DbReg X Z}
    (h : StaticWave.Triple.SecEvent3 (DeployTrial.reg π p P T y t) t D₀) :
    letI := p.params
    Shadow.Sub (SkeletonMixed.static (material p P T) y π t.2.1 t.2.2 t.1) D₀ := by
  let := p.params
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩
  · simp only [SkeletonMixed.static] at hz
    split_ifs at hz with hm
    cases hz
    exact h1 z hm
  · simp only [SkeletonMixed.static] at hx
    split_ifs at hx with hm
    cases hx
    exact h2 x hm
  · simp only [SkeletonMixed.static] at hx
    split_ifs at hx with hm
    cases hx
    exact h3 x hm

open scoped Classical in
/-- **The terminal leaf of the QRPM journal is held** in `B ∪ contactJ`, for any event `B` holding
every positive shadow hit (`ShadowHit`) of `startHw` over the live databases, at the mixed target of
the static selection and the digest tails of the pairs the journal `j` does not visit, covered by
`j.seen`; on a prepared world without surrogate coordinate hit, for a journal fitting the output's
log and saved with the calls `L`. -/
theorem leaf_held_of (t : SpongeKeys X Z) (hP : Prepared π p P T y f t)
    (hSur : letI := p.params
      ¬SurrogateHit (material p P T)
        (Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed) y)
    {j : @StaticWave.Journal p.params} {mo : StaticWave.Cut.Memo} {L : List Trial.Call}
    (hfit : letI := p.params
      StaticWave.Journal.Fits (Book.valid π p P T y t) (Book.reply p P T y) j o.2 mo)
    (hsaved : Book.Saved π p P T y f j L) (B : Set (Store p M))
    (hB : letI := p.params
      ∀ s : Store p M, ShadowHit π (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1)
        (fun _ _ ↦ mixed (material p P T) y
          (staticSel (material p P T).P (Book.data p P T y) (keccakAt π t.2.1 t.2.2 t.1)))
        (fun _ _ ↦ Event.pairTail (material p P T).P (Book.data p P T y).root (Book.visited p j))
        j.seen s.1 s.2.2 → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Paths.Joint.Coord p.params) M)
      (LeafGoodD (B ∪ contactJ (M := M) π p P T y f)
        (fun Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1) (leafI (M := M) π p P T y f t j L)
        Won 920 920 920)
      (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  obtain ⟨h, k, k'⟩ := t
  refine judge_heldD π p P T y f o _ _ _ fun L' ⟨s₀, hI, _, hag₀⟩ hrun hfresh s hInv hag ↦ ?_
  by_cases hcon : s ∈ contactJ π p P T y f
  · exact .inr hcon
  refine .inl ?_
  have hc := noContact_of_not_mem_contactJ π p P T y f hP.enabled hcon
  have hf := hP.cap
  have hok := hP.ok
  have hD := sub_static_of_sec hI.2.1
  have hrep := Book.Saved.reports π p P T y f hsaved fun c hc ↦ hI.2.2 c hc
  let R : Private.Bases := fun m ↦ (mo m).getD (Stopped.zeroBases m)
  have hR : ∀ m u, mo m = some u → R m = u := fun m u hm ↦ by simp [R, hm]
  have hlog := Book.logFits hf hD hok hfit hrep hR
  have hsW : Sub s.2.1 (frozen (material p P T) π y f) := hInv.1
  have hs₀ : Sub s₀.2.1 (frozen (material p P T) π y f) := hI.1.1
  set D₀ := s₀.1
  set A := SkeletonMixed.static (material p P T) y π k k' h
  set o' : Output := (o.1, o.2.filter fun e ↦ e.2.isSome) with ho'
  have hfresh' : fresh o' := fun hm ↦ hfresh (List.mem_filter.1 hm).1
  obtain ⟨hpar, hroot⟩ := Book.pk_spec hf (D₀ := D₀) R
  have hss : SameSigned (Book.trB p (o.2.filter fun e ↦ e.2.isSome)) (Book.trB p o.2) :=
    sameSigned_filter o.2 _ fun e ↦ by cases e.2 <;> rfl
  have hdom : Event.DominatedBy (disclosed (Book.keyF π (Book.total π p P T y f D₀) R)
      (Book.pkF π p P T (Book.total π p P T y f D₀) R)
      (Book.trB p (o.2.filter fun e ↦ e.2.isSome))) j.seen := by
    rw [disclosed_congr hss]
    exact dominatedBy_of_kept (Book.kept_dominates hf hfit hrep)
  have hU : ExtendsAll (union (SkeletonMixed.startHw (material p P T) y π f k k' h) s.1)
      (union (frozen (material p P T) π y f) (hwView A s.1)) :=
    extendsAll_overlay _ _ _
  obtain ⟨hreadF, hcases⟩ := judge_hit π p P T y hf (W₀ := s₀.2.1) (W := s.2.1) (A := A)
    (D := s.1) (D₀ := D₀) (L := L') R (o := o')
    (structTgt := fun _ _ ↦ mixed (material p P T) y
      (staticSel (material p P T).P (Book.data p P T y) (keccakAt π k k' h)))
    (covTail := fun _ _ ↦ Event.pairTail (material p P T).P (Book.data p P T y).root
      (Book.visited p j))
    (d := j.seen) (F' := SkeletonMixed.startHw (material p P T) y π f k k' h) (m := s.2.2)
    (visited := Book.visited p j) (Wp := s.2.1) (Ep := hwView A s.1)
    hsW hs₀ hc hD hag₀ hag hrun hfresh' hlog hU
    (fun _ _ ht ↦ mixed_of_graphTgt ht)
    (fun tl htl ↦ by rw [hpar, hroot] at htl; exact htl)
    (traceShaped _ _ _ _) hdom
    (fun hv hl ↦ (pairSigned_congr hss).2 (Book.visited_signed hf hfit hrep _ _ hv hl))
    hsW (Book.noContact_static hok hc) ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
    (fun hl ↦ Book.absent_chain hP hD R hfit hInv _ hl)
    (Book.absent_fleaf hP R hfit hrep hInv)
  rcases hcases with hb | hsur | ⟨hland, lay, hm⟩
  · exact hB s hb
  · exact (hSur hsur).elim
  · set fK := Book.keyF π (Book.total π p P T y f D₀) R
    set K : OtsKey := keyAt (index fK (Book.pkF π p P T (Book.total π p P T y f D₀) R)
      (decMessage o.1.1) (decSignature p o.1.2)) lay
    have hK : K ∈ activeKeys := mem_activeKeys.2 ⟨_, hland, rfl⟩
    have hsel := Book.sel_eq hf hD hok (R := R) K hK
    rw [hpar] at hm hsel
    exact hB s <| hit_of_encodingMatch (D₀.toDbs.fill)
      (fun x hx ↦ keccakTable_withBases_eq _ R x hx) hok.2.2.2.2.2.1 (Book.agree_withBases hD hok R)
      (K := K) (keyMessageValue_length fK _ _ K) hsel.symm hm hreadF hU

/-- **The terminal leaf of the QRPM journal is held** in `Book.bad … j j.seen ∪ contactJ`, on a
prepared world without surrogate coordinate hit, for a journal fitting the output's log and saved
with the calls `L`. -/
theorem leaf_held (t : SpongeKeys X Z) (hP : Prepared π p P T y f t)
    (hSur : letI := p.params
      ¬SurrogateHit (material p P T)
        (Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed) y)
    {j : @StaticWave.Journal p.params} {mo : StaticWave.Cut.Memo} {L : List Trial.Call}
    (hfit : letI := p.params
      StaticWave.Journal.Fits (Book.valid π p P T y t) (Book.reply p P T y) j o.2 mo)
    (hsaved : Book.Saved π p P T y f j L) :
    letI := p.params
    Held (T := recSpec (@Paths.Joint.Coord p.params) M)
      (LeafGoodD (Book.bad (M := M) π p P T y f t j j.seen ∪ contactJ (M := M) π p P T y f)
        (fun Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1) (leafI (M := M) π p P T y f t j L)
        Won 920 920 920)
      (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] :=
  letI := p.params
  leaf_held_of o t hP hSur hfit hsaved _ fun s hs ↦
    hs.mem_shadowBad (SkeletonMixed.dbGrade_start_profile79 p _ _ _ _ _ _ _) s.2.1

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
