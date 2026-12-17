module

public import Proof.Quantum.StaticWave.Opening
public import Proof.Quantum.StaticWave.StagedSigner

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Stopped Security Security.GraphView Security.Graph Security.PrunedGraph Concrete Completeness
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {S : Type} [DecidableEq S] {D : S → Type} {α : Type}

def Fetch.const (x : α) : Fetch D α := ⟨∅, fun _ ↦ x⟩

def Fetch.one (s : S) (g : D s → α) : Fetch D α :=
  ⟨{s}, fun u ↦ g (u ⟨_, Finset.mem_singleton_self s⟩)⟩

/-- The decoder has no reference to the original assignment. Padding outside its support
cannot affect an answer, by the path and selection congruences. -/
noncomputable def Fetch.part (f : Fetch D α) (fallback : α) {T : Finset S}
    (u : RevealVals D T) : α :=
  if h : f.need ⊆ T then f.decode (fun i ↦ u ⟨i.val, h i.property⟩) else fallback

theorem Fetch.part_eq (f : Fetch D α) (fallback : α) (v : (s : S) → D s) {T : Finset S}
    (h : f.need ⊆ T) : f.part fallback (restrictTo T v) = f.get v := by
  rw [part, dite_eq_left h]
  rfl

variable [Params]

/-- Addresses of disclosed pieces. A position with a public fixed value needs no oracle port.
A position whose value is determined by a hidden graph label needs just that coordinate. -/
structure Reader {S : Type} (D : S → Type) where
  label : Position → Fetch D HashOutput
  chain : Layer → TreeIndex → LeafIndex → ChainIndex → Fetch D Digest
  leaf : Index → FTree → FLeaf → Fetch D Digest

namespace Reader

variable (r : Reader D) (v : (s : S) → D s)

def labels : CanonicalGraphLabels := fun s ↦ (r.label s).get v

def starts (l : Layer) (t : TreeIndex) (a : LeafIndex) (i : ChainIndex) : Digest :=
  (r.chain l t a i).get v

def secrets : ForsSecrets := fun i κ j ↦ (r.leaf i κ j).get v

def table : HiddenGraph.Table := HiddenGraph.coordinates (r.starts v) (r.secrets v) (r.labels v)

noncomputable def positions (A : Finset Position) := A.biUnion fun s ↦ (r.label s).need

noncomputable def chainKeys (i : Index) (f : Found) : Finset S :=
  (Finset.univ : Finset Layer).biUnion fun l ↦
    (Finset.univ.filter fun j ↦ ((f l).2 j).val = 0).biUnion fun j ↦
      (r.chain l (treeIndexAt i l) (leafIndexAt i l) j).need

noncomputable def leafKeys (i : Index) (u : FTree → FLeaf) : Finset S :=
  Finset.univ.biUnion fun κ ↦ (r.leaf i κ (u κ)).need

noncomputable def support (a : Cell) (f : Found) :=
  r.positions (sigNeeds (ix a) (chosen a) f) ∪ r.chainKeys (ix a) f ∪ r.leafKeys (ix a) (chosen a)

noncomputable def approx {T : Finset S} (u : RevealVals D T) : CanonicalGraphLabels :=
  fun s ↦ (r.label s).part 0 u

noncomputable def approxTable {T : Finset S} (u : RevealVals D T) : HiddenGraph.Table :=
  HiddenGraph.coordinates (fun l t a i ↦ (r.chain l t a i).part 0 u)
    (fun i κ j ↦ (r.leaf i κ j).part 0 u) (r.approx u)

noncomputable def plan : Plan D where
  initial := ⟨(r.label Qrom.Graph.rootPos).need, fun u ↦ publicData (r.approx u)⟩
  messages i := ⟨r.positions (wordNeeds i), fun u ↦ publicData (r.approx u)⟩
  opening a f := ⟨r.support a f, fun u ↦ assemble (publicData (r.approx u)) (r.approxTable u) a f⟩

theorem agrees {A : Finset Position} {T : Finset S} (h : r.positions A ⊆ T) :
    ∀ s ∈ A, r.approx (restrictTo T v) s = r.labels v s := by
  intro s hs
  exact Fetch.part_eq _ _ _ (fun _ hu ↦ h (Finset.mem_biUnion.mpr ⟨s, hs, hu⟩))

theorem opening (a : Cell) (f : Found) :
    (r.plan.opening a f).get v = assemble (publicData (r.labels v)) (r.table v) a f := by
  let T := r.support a f
  have h : r.positions (sigNeeds (ix a) (chosen a) f) ⊆ T :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine opening_congr (fts := fun i κ j ↦ (r.leaf i κ j).part 0 (restrictTo T v))
    (ots := fun l t e j ↦ (r.chain l t e j).part 0 (restrictTo T v))
    (fts' := r.secrets v) (ots' := r.starts v) (r.agrees v h) ?_ ?_ _
  · intro κ
    exact Fetch.part_eq _ _ _ (fun _ hx ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _, hx⟩))
  · intro l j hj
    exact Fetch.part_eq _ _ _ (fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hx⟩⟩)))

theorem implements (P : PublicParameter) :
    Implements r.plan P v (publicData (r.labels v)) (r.table v) where
  root := congrArg truncateHash ((r.label Qrom.Graph.rootPos).part_eq 0 v (Finset.Subset.refl _))
  words a w := sequence_tryWord_congr P (ix a) (r.agrees v (Finset.Subset.refl _)) w 0
  signature := r.opening v

end Reader
end leanSphincs.QuantumGame.StaticWave.GraphSigner
