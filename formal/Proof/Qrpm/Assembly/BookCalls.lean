module

public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.EligibleStruct

@[expose] public section

/-!
# Saved pages report the actual table; the frozen `k` rows avoid the digest inputs

* `mem_grindR_scanCalls`: a cell of a stopped scan read by `yq` is a visited call of the scan, with
  its value the call's output.
* `keccakT_call`: the actual Keccak-256 of a one-block input is `outq` at the answers of its three
  reads in the total table.
* `Saved.reports`: a saved journal whose recorded calls are held by `D₀` reports the actual table
  `total π p P T y f D₀` on every page (the page's cells are off the frozen rows, `Saved.off`).
* `frozen_k_free`: a frozen `k` row at a digest input's entering rate is installed by setup, so it is
  hardwired in any register holding the setup programs (a hidden row has one block and its first
  block is apart from every `H_msg` input).
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical

/-! ## Scans and their calls -/

/-- **A cell of a stopped scan is a visited call**, with its value the call's output. -/
theorem mem_grindR_scanCalls (π : Equiv.Perm (X × Z)) (inp : Base → GraphSigner.Input)
    (hit : HashOutput → Bool) (q : Base → Trial.Ans) :
    ∀ (bs : List Base) {c : Base × HashOutput}, c ∈ grindR hit (Trial.yq π inp q) bs →
      (Trial.inState (inp c.1), q c.1) ∈ Trial.scanCalls π inp hit q bs ∧
        c.2 = Trial.yq π inp q c.1
  | [], _, h => by simp [grindR] at h
  | b :: bs, c, h => by
    rw [grindR, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., rfl⟩
    · by_cases hh : hit (Trial.yq π inp q b) = true
      · simp [hh] at h
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := mem_grindR_scanCalls π inp hit q bs h
        refine ⟨?_, h2⟩
        show _ ∈ (_ :: if hit (Trial.yq π inp q b) then [] else _)
        simp only [hh, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_of_mem _ h1

/-- **The actual Keccak-256 of a one-block input** is `outq` at the answers of its three reads. -/
theorem keccakT_call (π : Equiv.Perm (X × Z)) (p : Profile) (t0 : SpongeKeys X Z)
    (x : GraphSigner.Input) (q : Trial.Ans) (h1 : t0.2.1 (Trial.inState x).1 = q.1)
    (h2 : t0.2.2 (Trial.wq π (Trial.inState x) q).1 = q.2.1)
    (h3 : t0.1 (Trial.cq π (Trial.inState x) q) = q.2.2) :
    letI := p.params
    keccakT π p t0 x.val = Trial.outq π (Trial.inState x) q := by
  let _ := p.params
  have hl : x.val.length < 136 := by
    rcases x.2 with h | h <;> rw [h] <;> decide
  have hm : mid π t0.2.1 (Trial.inState x) = Trial.wq π (Trial.inState x) q := by
    simp only [mid, Trial.wq, h1]
  have hc : cap π t0.2.1 t0.2.2 (Trial.inState x) = Trial.cq π (Trial.inState x) q := by
    simp only [cap, hm, Trial.cq, h2]
  show Spec.keccakOf (toKeccak (spongePerm t0 π)) x.val = _
  rw [keccakOf_oneBlock _ hl]
  unfold Trial.outq
  simp only [toKeccak, Equiv.permCongr_symm, Equiv.permCongr_apply, readState,
    Equiv.apply_symm_apply, Equiv.symm_symm]
  change out256 (spongePerm (t0.1, t0.2.1, t0.2.2) π (Trial.inState x)).1 = _
  rw [spongePerm_eq, hc, hm, h3]

section rounds

variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)

/-- The programs of a round lie in the programs of every later prefix of its path. -/
theorem roundProgs_mem (s : Position) :
    ∀ (J : ℕ) (hJ : J < nBlk s) (i : ℕ) (hi : i ≤ J),
      ∀ c ∈ Deploy.roundProgs π mat y f (atBlock s i (by omega)),
        c ∈ Deploy.pathProgs π mat y f s J hJ
  | 0, hJ, i, hi => by
    obtain rfl : i = 0 := by omega
    exact fun c hc ↦ hc
  | J + 1, hJ, i, hi => by
    intro c hc
    rw [Deploy.pathProgs]
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact List.mem_append_left _ (roundProgs_mem s J (by omega) i (by omega) c hc)
    · exact List.mem_append_right _ hc

/-- A round of a row of a batch has its programs in the batch's programs. -/
theorem roundProgs_mem_batch {g : Batch} (r : Round) (hr : r.1.1 ∈ pathRows g) :
    ∀ c ∈ Deploy.roundProgs π mat y f r, c ∈ Deploy.batchProgs π mat y f g := by
  intro c hc
  refine List.mem_flatMap.2 ⟨r.1.1, hr, ?_⟩
  exact roundProgs_mem π mat y f r.1.1 _ _ r.1.2.val (by have := r.2; omega) c hc

end rounds

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey)

/-- The digest inputs of the scan are those of the graph data. -/
theorem dinp_val (m : Req) (b : Base) :
    letI := p.params
    (Trial.dinp p P T y f m b).val =
      digestAddr (material p P T).P (data p P T y).root (decMessage m) b := by
  let _ := p.params
  have hr : (Trial.pdata p P T y f).root = (data p P T y).root := by
    unfold Trial.pdata
    erw [(correct p P T y f).root]
  change digestAddr _ (Trial.pdata p P T y f).root _ _ = _
  rw [hr]

/-- **A saved journal reports the actual table** when the live databases hold its calls. -/
theorem Saved.reports {j : @Journal p.params} {L : List Trial.Call}
    (hs : Saved π p P T y f j L) {D₀ : DbReg X Z} (hfix : ∀ c ∈ L, Trial.FixD π c D₀) :
    letI := p.params
    ∀ r ∈ j.pages, reports π p P T y (total π p P T y f D₀) r := by
  let _ := p.params
  intro r hr c hc
  obtain ⟨a, hscan, hsub⟩ := hs.record r hr
  rw [hscan] at hc
  obtain ⟨hcall, hval⟩ := mem_grindR_scanCalls π _ _ a _ hc
  have hcL := hsub hcall
  obtain ⟨f1, f2, f3⟩ := hfix _ hcL
  have o1 := hs.off.2.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ c.1.1) hcL))
  have o2 := hs.off.2.2 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ (Trial.wq π c.1 c.2).1) hcL))
  have o3 := hs.off.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ Trial.cq π c.1 c.2) hcL))
  rw [hval, ← dinp_val p P T y f r.msg c.1]
  refine keccakT_call π p _ _ _ ?_ ?_ ?_
  · change ((frozen (material p P T) π y f).2.1 _).getD _ = _
    rw [o1, Option.getD_none]
    exact Dbs.fill_k f1
  · change ((frozen (material p P T) π y f).2.2 _).getD _ = _
    rw [o2, Option.getD_none]
    exact Dbs.fill_k' f2
  · change ((frozen (material p P T) π y f).1 _).getD _ = _
    rw [o3, Option.getD_none]
    exact Dbs.fill_h f3

/-! ## The frozen `k` rows at the digest inputs -/


/-- **A frozen `k` row at a digest input's entering rate is hardwired by setup**: if the register
holds the setup programs and its `k` cell at the entering rate is empty, so is the frozen row. -/
theorem frozen_k_free {M : Type} {s : Store p M}
    (hprog : letI := p.params; ∀ c ∈ Deploy.batchProgs π (material p P T) y f none, ProgOf s.2.1 c)
    (m : Req) (b : Base)
    (hfree : s.2.1.2.1 (Trial.inState (Trial.dinp p P T y f m b)).1 = none) :
    letI := p.params
    (frozen (material p P T) π y f).2.1 (Trial.inState (Trial.dinp p P T y f m b)).1 = none := by
  let _ := p.params
  by_contra hne
  obtain ⟨r, hr⟩ := (Joint.frozen_k_isSome (material p P T) π y f _).1
    (Option.ne_none_iff_isSome.mp hne)
  by_cases hrow : r.1.1 ∈ pathRows none
  · have hp := hprog _ (roundProgs_mem_batch π (material p P T) y f r hrow _ List.mem_cons_self)
    change s.2.1.2.1 (entr (material p P T) π (keys f).1 (keys f).2 y r.1.1 r.1.2.val).1 = _ at hp
    rw [entr_fst, ← xp, hr, hfree] at hp
    cases hp
  · have h1 := hidden_single_block hrow
    have h0 : r.1.2.val = 0 := by have := r.2; omega
    apply cell_head_ne_hmsg (material p P T).P (material p P T).P (material p P T).ots
      (material p P T).fts h1 (lab (material p P T) y) (Trial.pdata p P T y f).root
      (decMessage m) (toRand b)
    rw [head_blocks, head_blocks]
    congr 1
    rw [← xp_first (material p P T) y r h0, hr]
    have hin : Trial.inState (Trial.dinp p P T y f m b) =
        firstState Keccak.padFirst (Trial.dinp p P T y f m b).val := rfl
    rw [hin, firstState_eq]
    rfl

end leanSphincs.QuantumGame.Qrpm.Book
