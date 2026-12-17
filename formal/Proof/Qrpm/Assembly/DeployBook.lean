module

public import Proof.Qrpm.Assembly.DeploySafe
public import Proof.Qrpm.Assembly.Book

@[expose] public section

/-!
# The page of the signer's tail

The page `page msg w tr` of a scan `tr`: its batch is the batch `issued` by the tail.

* `mem_push`: the installed batches after the tail are those before and the issued one;
* `responseR_eq_reply`: the response of the tail is the reply of its page;
* `page_valid`: on a committed static table, the page of a stopped scan is valid;
* `page_eq`: every valid page is the page of its scan.
-/

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Matrix IPFunctor Paths Core GraphLabels Spec Private StaticWave StaticWave.Triple
  StaticWave.GraphSigner QuantumBridge Security Security.Graph Security.GraphView Concrete
  Completeness _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy GraphRuntime.Staged
open _root_.Quantum.Sponge hiding dw
open Stopped
open Qrom.Assembly.CommitRead (landed_ix)
open scoped Classical

section book

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)
  (f : JointKey) (t : (Z → X) × (X → Z) × (X → Z))

/-- **The installed batches after the tail**: those before and the issued one (`none` installed). -/
theorem mem_push {bs : List (@Batch p.params)} (hn : none ∈ bs) (tr : List (Base × HashOutput))
    (g : @Batch p.params) :
    g ∈ push π p P T y f t bs tr ↔ g ∈ bs ∨ g = issued π p P T y f t tr := by
  unfold push
  generalize issued π p P T y f t tr = o
  cases o with
  | none => exact ⟨Or.inl, fun h ↦ h.elim id fun e ↦ by rw [e]; exact hn⟩
  | some af => rw [List.mem_cons]; exact or_comm

/-- **The page of a scan**: its batch is the batch issued by the tail. -/
noncomputable def page (msg : Req) (w : Word) (tr : List (Base × HashOutput)) : @Page p.params :=
  letI := p.params
  ⟨msg, w, tr, issued π p P T y f t tr⟩

/-- The selection of the tail is the stopped counter search at the static table. -/
theorem foundAt_eq (a : Cell) :
    letI := p.params
    foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19) a =
      encodingsWith leanSphincs.Quantum.Selection.selectionCutoff
        (FixedTrial.keccakAt π t.2.1 t.2.2 t.1) (material p P T).P (Book.data p P T y) (ix a) := by
  let _ := p.params
  unfold foundAt
  erw [(correct p P T y f).words]
  rw [show (2 : ℕ) ^ 19 = leanSphincs.Quantum.Selection.selectionCutoff from rfl,
    eval_trials _ _ π t a]
  rfl

/-- **The response of the tail is the reply of its page.** -/
theorem responseR_eq_reply (msg : Req) (w : Word) (tr : List (Base × HashOutput)) :
    responseR π p P T y f t tr = Book.reply p P T y (page π p P T y f t msg w tr) := by
  let _ := p.params
  unfold responseR response Book.reply page issued
  generalize accepted digestLands tr = o
  cases o with
  | none => rfl
  | some a =>
    dsimp only
    generalize foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19) a = o
    cases o with
    | none => rfl
    | some found =>
      simp only [Option.map_some]
      erw [(correct p P T y f).signature]
      rfl

/-- **On a committed static table, the page of a stopped scan is valid.** -/
theorem page_valid
    (hc : letI := p.params; Qrom.Assembly.Commit.Committed (material p P T).P (Book.data p P T y)
      (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
    (msg : Req) (w : Word) (g : Base → HashOutput) :
    letI := p.params
    Book.valid π p P T y t
      (page π p P T y f t msg w (grindR digestLands g (window id (base w) (limit p)))) := by
  let _ := p.params
  refine ⟨⟨⟨g, rfl⟩, ?_⟩, fun a fnd hb ↦ ?_⟩
  · change accepted digestLands _ = (issued π p P T y f t _).map Prod.fst
    unfold issued
    split
    · next h => exact h
    · next a h =>
      obtain ⟨found, hf, -⟩ := Qrom.Assembly.Commit.Committed.encodingsWith_spec hc (landed_ix h)
      refine h.trans ?_
      rw [foundAt_eq π p P T y f t a]
      erw [hf]
      rfl
  · change issued π p P T y f t _ = some (a, fnd) at hb
    unfold issued at hb
    split at hb
    · cases hb
    · next a' h =>
      rw [foundAt_eq π p P T y f t a'] at hb
      obtain ⟨g', hg', e⟩ := Option.map_eq_some_iff.mp hb
      cases e
      exact hg'

/-- **Every valid page is the page of its scan.** -/
theorem page_eq (r : @Page p.params) (hv : Book.valid π p P T y t r) :
    letI := p.params
    page π p P T y f t r.msg r.word r.scan = r := by
  let _ := p.params
  obtain ⟨⟨-, hacc⟩, hb⟩ := hv
  obtain ⟨msg, w, sc, b⟩ := r
  change accepted digestLands sc = b.map Prod.fst at hacc
  change ∀ a fnd, b = some (a, fnd) → _ at hb
  unfold page
  congr 1
  unfold issued
  rw [hacc]
  cases b with
  | none => rfl
  | some af =>
    obtain ⟨a, fnd⟩ := af
    change Option.map (fun g ↦ (a, g)) (foundAt π t (Pruning.world p T y f) (schedule p P T)
      (material p P T).P (2^19) a) = some (a, fnd)
    rw [foundAt_eq π p P T y f t a, hb a fnd rfl]
    rfl

end book

end leanSphincs.QuantumGame.Qrpm.DeployTrial
