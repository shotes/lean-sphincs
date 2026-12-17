module

public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Security Security.GraphView Security.Graph Security.PrunedGraph Concrete Completeness
  Qrom.Assembly.Chunks _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

variable [Params] {S : Type} [DecidableEq S] {D : S → Type}

namespace Reader

variable (r : Reader D) (P : PublicParameter) (v : (s : S) → D s)

def secretNeed : Position → Finset S
  | .chain l t a i j => if j.val = 0 then (r.chain l t a i).need else ∅
  | .fleaf i κ j => (r.leaf i κ j).need
  | _ => ∅

noncomputable def sources (s : Position) := r.positions s.children.toFinset ∪ r.secretNeed s

/-- All the data needed to reconstruct the input, without exposing the output. -/
noncomputable def payload (s : Position) : Fetch D HashInput where
  need := r.sources s
  decode u := canonicalGraphInput P (fun l t a i ↦ (r.chain l t a i).part 0 u)
    (fun i κ j ↦ (r.leaf i κ j).part 0 u) s (r.approx u)

theorem payload_eq (s : Position) :
    (r.payload P s).get v = canonicalGraphInput P (r.starts v) (r.secrets v) s (r.labels v) := by
  have hc : ∀ c ∈ s.children, r.approx (restrictTo (r.sources s) v) c = r.labels v c :=
    fun c h ↦ r.agrees v (A := s.children.toFinset) Finset.subset_union_left c
      (List.mem_toFinset.mpr h)
  unfold payload Fetch.get
  dsimp only
  rw [canonicalGraphInput_congr _ _ _ _ _ (r.labels v)
    (fun c h ↦ congrArg truncateHash (hc c h))]
  cases s with
  | chain l t a i j =>
    by_cases h : j.val = 0
    · have hn : (r.chain l t a i).need ⊆ r.sources (.chain l t a i j) := by
        rw [sources, secretNeed, ite_eq_left h]; exact Finset.subset_union_right
      simp only [canonicalGraphInput, canonicalGraphSlots, ite_eq_left h, Fetch.part_eq _ _ _ hn, starts]
    · simp only [canonicalGraphInput, canonicalGraphSlots, ite_eq_right h]
  | fleaf i κ j =>
    have hn : (r.leaf i κ j).need ⊆ r.sources (.fleaf i κ j) := Finset.subset_union_right
    simp only [canonicalGraphInput, canonicalGraphSlots, Fetch.part_eq _ _ _ hn, secrets]
  | _ => rfl

end Reader

/-- The initial batch installs the entire internal skeleton, including all WOTS_PK and
FORS_ROOTS rows. It uses endpoints, not the inputs that produce those endpoints. -/
def internal : Position → Prop
  | .chain .. | .fleaf .. => False
  | _ => True

abbrev Batch := Option (Cell × Found)

/-- Publication is at an input, not an output. A digit of 15 discloses the endpoint
but programs no chain hash; a digit of 0 programs all fifteen. -/
def issued : Batch → Position → Prop
  | none, s => internal s
  | some (a,f), .chain l t e i j =>
    t = treeIndexAt (ix a) l ∧ e = leafIndexAt (ix a) l ∧ ((f l).2 i).val ≤ j.val
  | some (a,_), .fleaf i κ j => i = ix a ∧ j = chosen a κ
  | some _, _ => False

noncomputable def batchRows {I : Type} [Fintype I] (pos : I → Position) (b : Batch) : List I :=
  open Classical in (Finset.univ.filter fun i ↦ issued b (pos i)).toList

theorem mem_batchRows {I : Type} [Fintype I] {pos : I → Position} {b : Batch} {i : I} :
    i ∈ batchRows pos b ↔ issued b (pos i) := by
  open Classical in simp [batchRows]

/-- Exact test for visibility of an input before any further requests. -/
def exposed : Batch → Position → Prop
  | none, .chain _ _ _ _ j => j = Position.lastChainStep
  | none, _ => True
  | some (a,f), .chain l t e i j =>
    t = treeIndexAt (ix a) l ∧ e = leafIndexAt (ix a) l ∧ ((f l).2 i).val ≤ j.val + 1
  | some _, _ => True

theorem exposed_issued {b : Batch} {s : Position} (h : issued b s) : exposed b s := by
  rcases b with _ | ⟨a,f⟩ <;> cases s <;> simp only [issued, internal, exposed] at *
  exact ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩

theorem internal_children {s c : Position} (h : internal s) (hc : c ∈ s.children) :
    exposed none c := by
  cases s with
  | chain | fleaf => exact h.elim
  | leaf =>
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hc
    exact rfl
  | froots => obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hc; trivial
  | node | fnode =>
    rw [Position.children] at hc
    split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals cases hc
    all_goals subst c; trivial

theorem exposed_children {b : Batch} {s c : Position} (h : issued b s) (hc : c ∈ s.children) :
    exposed b c := by
  rcases b with _ | ⟨a,f⟩
  · exact internal_children h hc
  cases s with
  | chain l t e i j =>
    rw [Position.children] at hc
    split at hc
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨h.1, h.2.1, by dsimp only; rw [Nat.sub_add_cancel (by omega)]; exact h.2.2⟩
    · cases hc
  | fleaf => cases hc
  | _ => exact h.elim

theorem exposed_opening {a : Cell} {f : Found} {s : Position}
    (hs : s ∈ sigNeeds (ix a) (chosen a) f) : exposed (some (a,f)) s := by
  cases s with
  | chain =>
    obtain ⟨ht, he, -, eq⟩ := chain_mem_sigNeeds.mp hs
    exact ⟨ht, he, eq.ge⟩
  | _ => trivial

theorem exposed_words {i : Index} {s : Position} (hs : s ∈ wordNeeds i) : exposed none s := by
  cases s with
  | chain => exact (chain_not_mem_wordNeeds _ _ _ _ _ _ hs).elim
  | _ => trivial

/-- For every non-initial chain step there is exactly one potential hidden source.
The endpoint cannot be that source. -/
theorem exposed_prev_iff (b : Batch) (l : Layer) (t : TreeIndex) (e : LeafIndex) (i : ChainIndex)
    (j : ChainStep) (hj : 0 < j.val) :
    exposed b (.chain l t e i ⟨j.val - 1, by omega⟩) ↔ issued b (.chain l t e i j) := by
  rcases b with _ | ⟨a,f⟩
  · simp only [exposed, issued, internal, iff_false, Position.lastChainStep, Fin.ext_iff]
    have := j.isLt
    omega
  · simp only [exposed, issued, Nat.sub_add_cancel hj]

variable {J : Type} [DecidableEq J] {V : J → Type} (hsb : shakeBytes = 20480)
  (row : Position → Fetch (Field V) HashOutput)

theorem secretNeed_iff (s : Position) (u : J ⊕ Loc) :
    u ∈ (secretReader hsb row).secretNeed s ↔ ∃ c, locOf hsb s = some c ∧ u = .inr c := by
  cases s <;> simp only [Reader.secretNeed, locOf, secretReader, Fetch.one] <;>
    first | split <;> simp | simp

theorem opening_key_iff (hr : ∀ s c, Sum.inr c ∉ (row s).need)
    (a : Cell) (f : Found) {s : Position} {c : Loc} (h : locOf hsb s = some c) :
    Sum.inr c ∈ (secretReader hsb row).support a f ↔ issued (some (a,f)) s := by
  cases s with
  | chain l t e i j =>
    rw [locOf] at h
    split at h
    · rename_i hj
      cases h
      rw [chain_mem_support hsb row hr, issued, hj, Nat.le_zero]
    · cases h
  | fleaf i κ j => cases h; exact leaf_mem_support hsb row hr a f i κ j
  | _ => cases h

end leanSphincs.QuantumGame.StaticWave.GraphSigner
