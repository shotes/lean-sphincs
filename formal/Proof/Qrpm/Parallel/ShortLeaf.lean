module

public import Proof.Qrpm.Parallel.ShortEvent
public import Proof.Qrpm.Assembly.JudgeCasesLeaf

@[expose] public section

/-!
# The short terminal leaf of the QRPM journal

The judge's paid leaf pays the short event `bad7` (failure of `Good7` or a short reach of either
target on `union startHw D`) instead of the shadow ledger event `Book.bad`. The deterministic leaf
(`JudgeCases.leaf_held_of`) produces a positive shadow hit (`ShadowHit`): the actual tail of a
structural verifier hit, an encoding opening, or a covered digest input, reaching its target. Its
length is read off the target itself, never off a uniqueness argument:

* `length_le_of_mixed`: a tail carrying a mixed target has at most seven blocks: a graph target
  has `nBlk s ≤ 7` blocks (the 842-byte `WOTS_PK` input at a 136-byte rate, `Paths.nBlk_le`), an
  encoding opening one;
* `length_of_pairTail`: a digest tail has one block;
* `mem_shadow7_of_hit`: a shadow hit at targets carried only by short tails is a short reach, so in
  `shadow7`; `mem_bad7_of_hit`: its instance at the ledger's targets, in `bad7`;
* `leaf_held7`: the terminal leaf is held in `bad7 … j j.seen ∪ contactJ`, with the hypotheses of
  `JudgeCases.leaf_held`.

No path is identified through `Good7`, so the surrogate case and the replay of the signing log are
unchanged.
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases

open leanSphincs.QuantumBridge leanSphincs.Security Concrete
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths GraphTarget GraphLabels GraphSurrogate Shadow Core MixedTarget FixedTrial
  leanSphincs.Quantum.Selection GraphRuntime.Staged.Pruning
open Qrom.Assembly.JudgeLeaf (LeafGoodD)
open Judge (Held)
open _root_.Quantum.Xmss.Assembly (recSpec)
open Spec Qrom.Assembly.Commit

section length

variable [Params] {M : Mat} {y : Round → X} {sel : Qrom.Assembly.SelMem} {t : List X}

/-- **A mixed target sits on a tail of at most seven blocks**: a graph target on `nBlk s ≤ 7`, an
encoding opening on one. -/
theorem length_le_of_mixed {v : Bits 160} (h : mixed M y sel t = some v) : t.length ≤ 7 := by
  rcases hg : graphTgt M y t with _ | w
  · rw [mixed_of_graphTgt_none hg] at h
    by_cases hex : ∃ K x, EncOpen M.P (GraphView.publicData (lab M y)) t K x
    · obtain ⟨K, x, hK⟩ := hex
      rw [hK.length]
      omega
    · rw [encTgt160_eq_none fun K x hK ↦ hex ⟨K, x, hK⟩] at h
      cases h
  · obtain ⟨s, -, hl, -⟩ := graphTgt_eq_some_iff.1 hg
    rw [hl]
    exact nBlk_le s

/-- **A digest tail has one block.** -/
theorem length_of_pairTail {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} (h : Event.pairTail parameter root signed t = true) :
    t.length = 1 := by
  obtain ⟨m, r, rfl, -⟩ := Event.pairTail_eq_true_iff.1 h
  exact length_blocks_hmsg _ _ _ _

/-- **A shadow hit at targets on short tails is in the short shadow event.** -/
theorem mem_shadow7_of_hit {Mem : Type} {π : Equiv.Perm (X × Z)} {F : Hw X Z}
    {str : List X → Option (Bits 160)} {cov : List X → Bool}
    {d : Multiset Security.ForsPrice.View} (hs : ∀ t v, str t = some v → t.length ≤ 7)
    (hc : ∀ t, cov t = true → t.length ≤ 7) {D : DbReg X Z} {m : Mem}
    (h : ShadowHit π F (fun _ _ ↦ str) (fun _ _ ↦ cov) d D m) (W : Hw X Z) :
    (D, W, m) ∈ Short.shadow7 π F str cov d := by
  rcases h with ⟨tl, v, ht, hr⟩ | ⟨tl, x, ht, hr, hx⟩
  · exact Short.mem_shadow7_of_struct ht ⟨hr, hs _ _ ht⟩ W m
  · exact Short.mem_shadow7_of_cov ht ⟨hr, hc _ ht⟩ hx W m

end length

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Private.Word} {T : Private.Table} {y : @Round p.params → X} {f : JointKey}
  {t : SpongeKeys X Z} {j : @StaticWave.Journal p.params}

/-- **A shadow hit at the ledger's targets is in the short event**: its tail carries a mixed target
or is a digest tail, so it is short. -/
theorem mem_bad7_of_hit {d : Multiset (@Security.ForsPrice.View p.params)} {s : Store p M}
    (h : letI := p.params
      ShadowHit π (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1)
        (fun _ _ ↦ mixed (material p P T) y
          (staticSel (material p P T).P (Book.data p P T y) (keccakAt π t.2.1 t.2.2 t.1)))
        (fun _ _ ↦ Event.pairTail (material p P T).P (Book.data p P T y).root (Book.visited p j))
        d s.1 s.2.2) :
    s ∈ Short.bad7 (M := M) π p P T y f t j d := by
  let _ : Params := p.params
  exact mem_shadow7_of_hit (fun _ _ ↦ length_le_of_mixed)
    (fun _ ht ↦ by rw [length_of_pairTail ht]; omega) h s.2.1

variable (o : Output)

open scoped Classical in
/-- **The terminal leaf of the QRPM journal is held in the short event** `bad7 … j j.seen ∪
contactJ`, on a prepared world without surrogate coordinate hit, for a journal fitting the output's
log and saved with the calls `L`. -/
theorem leaf_held7 (t : SpongeKeys X Z) (hP : Prepared π p P T y f t)
    (hSur : letI := p.params
      ¬SurrogateHit (material p P T)
        (Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed) y)
    {j : @StaticWave.Journal p.params} {mo : StaticWave.Cut.Memo} {L : List Trial.Call}
    (hfit : letI := p.params
      StaticWave.Journal.Fits (Book.valid π p P T y t) (Book.reply p P T y) j o.2 mo)
    (hsaved : Book.Saved π p P T y f j L) :
    letI := p.params
    Held (T := recSpec (@Paths.Joint.Coord p.params) M)
      (LeafGoodD (Short.bad7 (M := M) π p P T y f t j j.seen ∪ contactJ (M := M) π p P T y f)
        (fun Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1) (leafI (M := M) π p P T y f t j L)
        Won 920 920 920)
      (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] :=
  leaf_held_of o t hP hSur hfit hsaved _ fun _ hs ↦ mem_bad7_of_hit hs

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
