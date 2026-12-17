module

public import Proof.Qrpm.Assembly.Programmed
public import Proof.Qrom.Assembly.IssuedCover

@[expose] public section

/-!
# Deterministic coverage of the programmed reads by the installed batches

After a list `bs` of installation batches containing the initial batch `none`, the joint
coordinates any fetch or path opening of `programmed` may have read lie in `Seen hsb bs`: every
key coordinate, the rounds of the installed path rows and the last rounds of the exposed retained
positions, the private words keyed by issued positions, and the public surrogates' slot.

* **The reads are seen**: the payload and every round of each installed path row, including the
  positive steps of pruned chains (`install_needs`), the plan's initial and message fetches
  (`schedule_initial_need`, `schedule_messages_need`), the opening after its batch
  (`schedule_opening_need`) and the boundary (`boundary_need_subset`).
* **Hidden inputs stay unseen** (`hidden_unseen`): a position no batch installs reads either its
  own private word, or the last round of its unique retained child, and that coordinate is not
  seen.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Classical

section seen

variable [Params] (hsb : shakeBytes = 20480)

/-- **The seen joint coordinates** after the batches `bs`: all keys, the rounds of installed path
rows and the last round of exposed retained positions, the surrogates' slot, and the words keyed
by positions issued by a batch. -/
noncomputable def Seen (bs : List Batch) : Finset Joint.Coord :=
  ((Finset.univ.filter fun r : Round ↦ ∃ g ∈ bs, r.1.1 ∈ pathRows g ∨
      (r = lastR r.1.1 ∧ active r.1.1 ∧ exposed g r.1.1)).disjSum Finset.univ).disjSum
    (Finset.univ.filter fun c : Qrom.Assembly.Chunks.Loc ↦
      c.1 = Qrom.Assembly.Chunks.surSlot ∨
        ∃ g ∈ bs, ∃ s, issued g s ∧ Qrom.Assembly.Chunks.locOf hsb s = some c)

variable {hsb} {bs bs' : List Batch}

theorem round_mem_Seen {r : Round} :
    Sum.inl (Sum.inl r) ∈ Seen hsb bs ↔ ∃ g ∈ bs, r.1.1 ∈ pathRows g ∨
      (r = lastR r.1.1 ∧ active r.1.1 ∧ exposed g r.1.1) := by
  simp only [Seen, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]

theorem key_mem_Seen (x : X ⊕ X) : Sum.inl (Sum.inr x) ∈ Seen hsb bs := by
  simp only [Seen, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_univ]

theorem loc_mem_Seen {c : Qrom.Assembly.Chunks.Loc} :
    Sum.inr c ∈ Seen hsb bs ↔ c.1 = Qrom.Assembly.Chunks.surSlot ∨
      ∃ g ∈ bs, ∃ s, issued g s ∧ Qrom.Assembly.Chunks.locOf hsb s = some c := by
  simp only [Seen, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Seen_mono (h : bs ⊆ bs') : Seen hsb bs ⊆ Seen hsb bs' := by
  rintro ((r | x) | c) hu
  · obtain ⟨g, hg, hr⟩ := round_mem_Seen.mp hu
    exact round_mem_Seen.mpr ⟨g, h hg, hr⟩
  · exact key_mem_Seen x
  · rcases loc_mem_Seen.mp hu with hs | ⟨g, hg, hr⟩
    · exact loc_mem_Seen.mpr (.inl hs)
    · exact loc_mem_Seen.mpr (.inr ⟨g, h hg, hr⟩)

theorem seen_cons (g : Batch) : Seen hsb bs ⊆ Seen hsb (g :: bs) :=
  Seen_mono (List.subset_cons_self g bs)

theorem round_mem_Seen_of_pathRows {g : Batch} (hg : g ∈ bs) {r : Round}
    (hr : r.1.1 ∈ pathRows g) : Sum.inl (Sum.inl r) ∈ Seen hsb bs :=
  round_mem_Seen.mpr ⟨g, hg, .inl hr⟩

theorem lastR_mem_Seen {g : Batch} (hg : g ∈ bs) {c : Position} (ha : active c)
    (he : exposed g c) : Sum.inl (Sum.inl (lastR c)) ∈ Seen hsb bs :=
  round_mem_Seen.mpr ⟨g, hg, .inr ⟨rfl, ha, he⟩⟩

theorem keyed_of_locOf {s : Position} {c : Qrom.Assembly.Chunks.Loc}
    (h : Qrom.Assembly.Chunks.locOf hsb s = some c) : Qrom.Graph.keyed s := by
  cases s with
  | chain l t a i j =>
    simp only [Qrom.Assembly.Chunks.locOf] at h
    split at h
    · rename_i hj
      exact hj
    · cases h
  | fleaf => trivial
  | _ => cases h

theorem locOf_of_keyed {s : Position} (h : Qrom.Graph.keyed s) :
    ∃ c, Qrom.Assembly.Chunks.locOf hsb s = some c := by
  cases s with
  | chain l t a i j =>
    exact ⟨Qrom.Assembly.Chunks.chainLoc l t a i, ite_eq_left (show j.val = 0 from h)⟩
  | fleaf => exact ⟨_, rfl⟩
  | _ => exact h.elim

variable (sur : Fin maxLayerHeight → Digest)

theorem label_need_subset {g : Batch} (hg : g ∈ bs) {c : Position} (hc : exposed g c) :
    (label sur c).need ⊆ Seen hsb bs := by
  intro u hu
  unfold label at hu
  split at hu
  · rename_i ha
    obtain rfl := Finset.mem_singleton.mp hu
    exact lastR_mem_Seen hg ha hc
  · exact absurd hu (Finset.notMem_empty u)

theorem label_need_inactive {c : Position} (hn : ¬active c) : (label sur c).need = ∅ := by
  unfold label
  rw [ite_eq_right hn]
  rfl

theorem positions_subset {g : Batch} (hg : g ∈ bs) {A : Finset Position}
    (hA : ∀ c ∈ A, exposed g c) :
    (secretReader hsb (label sur)).positions A ⊆ Seen hsb bs :=
  Finset.biUnion_subset.mpr fun c hc ↦ label_need_subset sur hg (hA c hc)

/-- **The payload of an installed path row is seen.** An issued row's children are exposed by the
same batch and its keyed word is keyed by an issued position. A positive step of a pruned chain
reads only its pruned predecessor's public label. -/
theorem payload_need_subset (A : PublicParameter) {g : Batch} (hg : g ∈ bs) {s : Position}
    (hs : s ∈ pathRows g) : ((secretReader hsb (label sur)).payload A s).need ⊆ Seen hsb bs := by
  change (secretReader hsb (label sur)).positions s.children.toFinset ∪
    (secretReader hsb (label sur)).secretNeed s ⊆ _
  by_cases hi : issued g s
  · refine Finset.union_subset
      (positions_subset sur hg fun c hc ↦ exposed_children hi (List.mem_toFinset.mp hc)) ?_
    intro u hu
    obtain ⟨c, hc, rfl⟩ := (secretNeed_iff hsb (label sur) s u).mp hu
    exact loc_mem_Seen.mpr (.inr ⟨g, hg, s, hi, hc⟩)
  obtain ⟨rfl, hn, hk⟩ := (mem_pathRows.mp hs).resolve_left hi
  refine Finset.union_subset ?_ fun u hu ↦ ?_
  · cases s with
    | chain l t a i j =>
      have hj : 0 < j.val := Nat.pos_of_ne_zero hk
      intro u hu
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hu
      rw [List.mem_toFinset, Position.children, dite_eq_left hj, List.mem_singleton] at hc
      subst hc
      have hu' : u ∈ (label sur (Position.chain l t a i ⟨j.val - 1, by omega⟩)).need := hu
      rw [label_need_inactive sur (c := Position.chain l t a i ⟨j.val - 1, by omega⟩) hn] at hu'
      exact absurd hu' (Finset.notMem_empty u)
    | fleaf => exact (hk trivial).elim
    | _ => exact (hi trivial).elim
  · obtain ⟨c, hc, -⟩ := (secretNeed_iff hsb (label sur) s u).mp hu
    exact absurd (keyed_of_locOf hc) hk

theorem initial_need_subset (hb : none ∈ bs) :
    (secretReader hsb (label sur)).plan.initial.need ⊆ Seen hsb bs :=
  label_need_subset sur hb (Qrom.Assembly.Staged.exposed_treePosition _ _ _ _ _)

theorem messages_need_subset (hb : none ∈ bs) (i : Index) :
    ((secretReader hsb (label sur)).plan.messages i).need ⊆ Seen hsb bs :=
  positions_subset sur hb fun _ hc ↦ exposed_words hc

/-- **The opening is seen after its batch**: its labels are exposed by the batch and its keys
are keyed by positions the batch issues. -/
theorem opening_need_subset {a : Cell} {f : Found} (hg : some (a, f) ∈ bs) :
    ((secretReader hsb (label sur)).plan.opening a f).need ⊆ Seen hsb bs := by
  refine Finset.union_subset (Finset.union_subset
    (positions_subset sur hg fun _ hc ↦ exposed_opening hc) ?_) ?_
  · intro u hu
    obtain ⟨l, j, hj, rfl⟩ := (mem_chainKeys hsb (label sur) (ix a) f u).mp (by convert hu)
    refine loc_mem_Seen.mpr (.inr ⟨_, hg, .chain l (treeIndexAt (ix a) l) (leafIndexAt (ix a) l) j
      ⟨0, by have := two_le_chainLength; omega⟩, ⟨rfl, rfl, hj.le⟩, ?_⟩)
    simp [Qrom.Assembly.Chunks.locOf]
  · intro u hu
    obtain ⟨κ, rfl⟩ := (mem_leafKeys hsb (label sur) (ix a) (chosen a) u).mp (by convert hu)
    exact loc_mem_Seen.mpr (.inr ⟨_, hg, .fleaf (ix a) κ (chosen a κ), ⟨rfl, rfl⟩, rfl⟩)

/-- **Hidden inputs stay unseen.** After batches including `none`, a position no batch installs
reads either its own private word, or the last round of its unique retained child, and that
coordinate is not seen. -/
theorem hidden_unseen (hb : none ∈ bs) {s : Position} (h : ∀ g ∈ bs, s ∉ pathRows g) :
    (∃ c, Qrom.Assembly.Chunks.locOf hsb s = some c ∧ Sum.inr c ∉ Seen hsb bs) ∨
      ∃ c, s.children = [c] ∧ active c ∧ Sum.inl (Sum.inl (lastR c)) ∉ Seen hsb bs := by
  rcases hidden_source hb h with hk | ⟨c, hc, ha, he⟩
  · obtain ⟨c, hc⟩ := locOf_of_keyed (hsb := hsb) hk
    refine .inl ⟨c, hc, fun hm ↦ ?_⟩
    rcases loc_mem_Seen.mp hm with hs | ⟨g, hg, s', hi, hs'⟩
    · exact Qrom.Assembly.Staged.locOf_fst_ne_surSlot hc hs
    · exact h g hg (mem_pathRows.mpr
        (.inl (Qrom.Assembly.Chunks.locOf_injective hsb hs' hc ▸ hi)))
  · refine .inr ⟨c, hc, ha, fun hm ↦ ?_⟩
    obtain ⟨g, hg, hr | ⟨-, -, hx⟩⟩ := round_mem_Seen.mp hm
    · rcases mem_pathRows.mp hr with hi | ⟨-, hn, -⟩
      · exact he g hg (exposed_issued hi)
      · exact hn ha
    · exact he g hg hx

end seen

/-! ## The programmed game -/

variable (p : Profile) (P : Word) (T : Table)

theorem boundary_need_subset {bs : List (@Batch p.params)} :
    letI := p.params
    (boundary Val).need ⊆ Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs := by
  let _ := p.params
  intro u hu
  obtain ⟨i, -, rfl⟩ := (@Finset.mem_image _ _ (fun a b ↦ instDecidableEqSum a b) _ _ _).mp hu
  exact loc_mem_Seen.mpr (.inl (surSlot_eq p).symm)

/-- **The installed rows are seen**: each row of an installed batch, including the positive steps
of pruned chains, has a seen payload and seen rounds. The keys are always seen (`key_mem_Seen`). -/
theorem install_needs {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    {s : @Position p.params} (hs : letI := p.params; s ∈ pathRows g) :
    letI := p.params
    ((reader p P T).payload (material p P T).P s).need ⊆
        Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs ∧
      ∀ r : Round, r.1.1 = s →
        Sum.inl (Sum.inl r) ∈ Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs := by
  let _ := p.params
  exact ⟨payload_need_subset _ _ hg hs, fun r hr ↦ round_mem_Seen_of_pathRows hg (hr ▸ hs)⟩

theorem schedule_initial_need {bs : List (@Batch p.params)} (hb : none ∈ bs) :
    letI := p.params
    (schedule p P T).initial.need ⊆ Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs := by
  let _ := p.params
  exact initial_need_subset _ hb

theorem schedule_messages_need {bs : List (@Batch p.params)} (hb : none ∈ bs)
    (i : @Index p.params) :
    letI := p.params
    ((schedule p P T).messages i).need ⊆ Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs := by
  let _ := p.params
  exact messages_need_subset _ hb i

theorem schedule_opening_need {bs : List (@Batch p.params)} {a : Cell}
    {f : @Found p.params} (hg : some (a, f) ∈ bs) :
    letI := p.params
    ((schedule p P T).opening a f).need ⊆ Seen (Qrom.Assembly.Chunks.shakeBytes_profile p) bs := by
  let _ := p.params
  exact opening_need_subset _ hg

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

end
