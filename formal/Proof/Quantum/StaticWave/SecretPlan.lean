module

public import Proof.Quantum.StaticWave.FetchPlan
public import Proof.Qrom.Assembly.SecretChunkLocs

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Private Stopped Security Security.GraphView Security.Graph Security.PrunedGraph Concrete
  Qrom.Assembly.Chunks _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {J : Type} [DecidableEq J] {V : J → Type}

/-- A coordinate is either one of the oracle-specific rows, or exactly one 20-byte
private word. In particular this does not use `Private.Stream` as a reveal label. -/
abbrev Field (V : J → Type) : J ⊕ Loc → Type
  | .inl j => V j
  | .inr _ => Word

def assign (rows : (j : J) → V j) (T : Table) : (s : J ⊕ Loc) → Field V s
  | .inl j => rows j
  | .inr c => split T c

/-- The change of coordinates used when averaging the recorded experiment. -/
def splitEquiv (V : J → Type) : (((j : J) → V j) × Table) ≃ ((s : J ⊕ Loc) → Field V s) where
  toFun x := assign x.1 x.2
  invFun v := (fun j ↦ v (.inl j), split.symm fun c ↦ v (.inr c))
  left_inv x := Prod.ext rfl (split.symm_apply_apply x.2)
  right_inv v := by
    funext s
    cases s with
    | inl => rfl
    | inr c => exact congrFun (split.apply_symm_apply (fun c ↦ v (.inr c))) c

variable [Params] (hsb : shakeBytes = 20480)
  (row : Position → Fetch (Field V) HashOutput)

noncomputable def secretReader : Reader (Field V) where
  label := row
  chain l t a i := Fetch.one (.inr (chainLoc l t a i)) digestOf
  leaf i κ j := Fetch.one (.inr (leafLoc hsb i κ j)) digestOf

theorem implements_secret (P : Word) (T : Table) (rows : (j : J) → V j) (Y : CanonicalGraphLabels)
    (hr : ∀ s, (row s).get (assign rows T) = Y s) :
    Implements (secretReader hsb row).plan (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed)
      (assign rows T) (publicData Y) (HiddenGraph.coordinates
        (Qrom.Graph.otsT (Wots.shakeTable P T) Wots.privSeed)
        (Qrom.Graph.ftsT (Wots.shakeTable P T) Wots.privSeed) Y) := by
  let r := secretReader hsb row
  have hy : r.labels (assign rows T) = Y := funext hr
  have ho : r.starts (assign rows T) = Qrom.Graph.otsT (Wots.shakeTable P T) Wots.privSeed :=
    funext fun l ↦ funext fun t ↦ funext fun a ↦ funext fun i ↦ (otsT_eq P T hsb _ l t a i).symm
  have hf : r.secrets (assign rows T) = Qrom.Graph.ftsT (Wots.shakeTable P T) Wots.privSeed :=
    funext fun i ↦ funext fun κ ↦ funext fun j ↦ (ftsT_eq P T hsb _ i κ j).symm
  rw [← hy, ← ho, ← hf]
  exact r.implements _ _

theorem mem_chainKeys (i : Index) (f : Found) (s : J ⊕ Loc) :
    s ∈ (secretReader hsb row).chainKeys i f ↔ ∃ l j, ((f l).2 j).val = 0 ∧
      s = .inr (chainLoc l (treeIndexAt i l) (leafIndexAt i l) j) := by
  simp only [Reader.chainKeys, secretReader, Fetch.one, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_filter, Finset.mem_singleton]

theorem mem_leafKeys (i : Index) (u : FTree → FLeaf) (s : J ⊕ Loc) :
    s ∈ (secretReader hsb row).leafKeys i u ↔ ∃ κ, s = .inr (leafLoc hsb i κ (u κ)) := by
  simp only [Reader.leafKeys, secretReader, Fetch.one, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]

/-- In particular, revealing a sibling *label* never reveals its preimage. -/
theorem leaf_mem_support (hrow : ∀ s c, Sum.inr c ∉ (row s).need)
    (a : Cell) (f : Found) (i : Index) (κ : FTree) (j : FLeaf) :
    Sum.inr (leafLoc hsb i κ j) ∈ (secretReader hsb row).support a f ↔
      i = ix a ∧ j = chosen a κ := by
  have hn : Sum.inr (leafLoc hsb i κ j) ∉
      (secretReader hsb row).positions (sigNeeds (ix a) (chosen a) f) := by
    intro h
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp h
    exact hrow s _ hs
  rw [Reader.support, Finset.mem_union, Finset.mem_union, mem_chainKeys, mem_leafKeys]
  constructor
  · rintro ((h | ⟨l, k, _, h⟩) | ⟨κ', h⟩)
    · exact absurd h hn
    · exact False.elim (chainLoc_ne_leafLoc hsb _ _ _ _ _ _ _ (Sum.inr.inj h.symm))
    · obtain ⟨rfl, rfl, rfl⟩ := (leafLoc_inj hsb).mp (Sum.inr.inj h)
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .inr ⟨κ, rfl⟩

theorem chain_mem_support (hrow : ∀ s c, Sum.inr c ∉ (row s).need)
    (a : Cell) (f : Found) (l : Layer) (t : TreeIndex) (e : LeafIndex) (j : ChainIndex) :
    Sum.inr (chainLoc l t e j) ∈ (secretReader hsb row).support a f ↔
      t = treeIndexAt (ix a) l ∧ e = leafIndexAt (ix a) l ∧ ((f l).2 j).val = 0 := by
  have hn : Sum.inr (chainLoc l t e j) ∉
      (secretReader hsb row).positions (sigNeeds (ix a) (chosen a) f) := by
    intro h
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp h
    exact hrow s _ hs
  rw [Reader.support, Finset.mem_union, Finset.mem_union, mem_chainKeys, mem_leafKeys]
  constructor
  · rintro ((h | ⟨l', k, hk, h⟩) | ⟨κ, h⟩)
    · exact absurd h hn
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := chainLoc_inj.mp (Sum.inr.inj h)
      exact ⟨rfl, rfl, hk⟩
    · exact False.elim (chainLoc_ne_leafLoc hsb _ _ _ _ _ _ _ (Sum.inr.inj h))
  · rintro ⟨rfl, rfl, h⟩
    exact .inl (.inr ⟨l, j, h, rfl⟩)

end leanSphincs.QuantumGame.StaticWave.GraphSigner
