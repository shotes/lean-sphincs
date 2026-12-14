module

public import Proof.MultiUser.Reduction.Layout

@[expose] public section

/-!
# The number of hashes of a key

The bound on the tables that are not `Good` counts the parts of `sep` and the encodings of a key
(`count_le`): at most twice `hashCount`, a closed form that counts per WOTS+C key its `2^32`
encodings, `v (w - 1)` chain steps, its derivation, its public key, a tree node and its `v` secrets;
per FORS instance its `k` derivations, `k 2^a` secrets, `k 2^a` leaves, at most `k 2^a` nodes and
`T_k`; and the spine, the derivation of the surrogates and the surrogates. For the keys of height
`30` in `3` layers of height `5` and below, with `17` FORS trees of height `10`, `hashCount` is at most
`2^62 + 2^58` (`hashCount_h30`).
-/

namespace leanSphincs.MultiUser.Core

variable [Params]

/-- The powers of two below `2^H` add up to at most `2^H`. -/
theorem sum_pow_sub_le {n H : ℕ} (hn : n ≤ H) : ∑ z : Fin n, 2 ^ (H - (z.val + 1)) ≤ 2 ^ H := by
  rcases Nat.eq_zero_or_pos H with h0 | h0
  · subst h0
    obtain rfl : n = 0 := by omega
    simp
  · calc ∑ z : Fin n, 2 ^ (H - (z.val + 1))
        ≤ ∑ z : Fin n, 2 ^ (H - 1) / 2 ^ z.val := Finset.sum_le_sum fun z _ => by
          rw [Nat.pow_div (by have := z.isLt; omega) (by norm_num)]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = ∑ z ∈ Finset.range n, 2 ^ (H - 1) / 2 ^ z :=
          Fin.sum_univ_eq_sum_range (fun z => 2 ^ (H - 1) / 2 ^ z) n
      _ ≤ 2 ^ (H - 1) * 2 / (2 - 1) := Nat.geom_sum_le (by norm_num) _ _
      _ = 2 ^ H := by
          rw [show 2 - 1 = 1 from rfl, Nat.div_one, ← pow_succ]
          congr 1
          omega

/-! ## The WOTS+C keys -/

/-- The WOTS+C keys of a key: one per leaf of every tree of every layer. -/
def keyCount : ℕ := ∑ l : Layer, 2 ^ treeBits l * 2 ^ layerHeight l

theorem card_keyAt : Fintype.card KeyAt = keyCount := by
  unfold instFintypeKeyAt keyCount
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Layer `l` (from the top) has `2^(h - lowerHeight (d - 1 - l))` WOTS+C keys. -/
theorem keyCount_eq :
    keyCount = ∑ l ∈ Finset.range numLayers, 2 ^ (totalHeight - lowerHeight * (numLayers - 1 - l)) := by
  unfold keyCount
  rw [← Fin.sum_univ_eq_sum_range (fun l => 2 ^ (totalHeight - lowerHeight * (numLayers - 1 - l)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := heightBelow_add_layerHeight_le l
  rw [← pow_add]
  congr 1
  unfold treeBits
  show totalHeight - (heightBelow l + layerHeight l) + layerHeight l =
    totalHeight - lowerHeight * (numLayers - 1 - l.val)
  have hb : heightBelow l = lowerHeight * (numLayers - 1 - l.val) := rfl
  omega

/-! ## The nodes of a key -/

theorem card_hnode_le :
    Fintype.card HNode ≤ keyCount * (3 + numChains * (chainLength - 1) + 2 ^ 32) +
      (layerHeight topLayer - keptHeight topLayer) + 1 := by
  have htree : ∑ x : Layer, 2 ^ treeBits x * ∑ z : Fin (keptHeight x), 2 ^ (layerHeight x - (z.val + 1)) ≤
      keyCount :=
    Finset.sum_le_sum fun x _ =>
      Nat.mul_le_mul_left _ (sum_pow_sub_le (keptHeight_le_layerHeight x))
  rw [← card_keyAt] at htree ⊢
  unfold instFintypeHNode
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_unit]
  rw [show Fintype.card Counter = 2 ^ 32 from Fintype.card_bitVec 32]
  have e1 : Fintype.card KeyAt * (3 + numChains * (chainLength - 1) + 2 ^ 32) =
      3 * Fintype.card KeyAt + Fintype.card KeyAt * (numChains * (chainLength - 1)) +
        Fintype.card KeyAt * 2 ^ 32 := by ring
  omega

theorem card_fnode_le :
    Fintype.card FNode ≤ 2 ^ totalHeight * (forsTrees * (2 * 2 ^ forsHeight + 1) + 1) := by
  have hsum : ∑ x : FLevel, 2 ^ (forsHeight - (x.val + 1)) ≤ 2 ^ forsHeight :=
    sum_pow_sub_le le_rfl
  have h1 : forsTrees * ∑ x : FLevel, 2 ^ (forsHeight - (x.val + 1)) ≤ forsTrees * 2 ^ forsHeight :=
    Nat.mul_le_mul_left _ hsum
  have h2 : 2 ^ totalHeight * (forsTrees * ∑ x : FLevel, 2 ^ (forsHeight - (x.val + 1))) ≤
      2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) := Nat.mul_le_mul_left _ h1
  unfold instFintypeFNode
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have e : 2 ^ totalHeight * (forsTrees * (2 * 2 ^ forsHeight + 1) + 1) =
      2 ^ totalHeight * forsTrees + 2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) +
        2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) + 2 ^ totalHeight := by ring
  omega

/-! ## The parts of `sep` -/

/-- The secrets that the derivations are read for, as parts. -/
def secPart :
    (KeyAt × ChainIndex) ⊕ ((Index × FTree × FLeaf) ⊕
      Fin (layerHeight topLayer - keptHeight topLayer)) → Ix × Tag
  | .inl (key, c) => (.inl (.wsec key), .sec ⟨c.val, chain_lt_shakeSlots c⟩)
  | .inr (.inl (idx, κ, j)) => (.inr (.fsec idx κ), .sec ⟨j.val, leaf_lt_shakeSlots j⟩)
  | .inr (.inr s) =>
    (.inl .sur, .sec ⟨s.val, by
      have := s.isLt; have := layerHeight_lt_shakeSlots topLayer; omega⟩)

/-- The parts of `sep` that are secrets are at most the secrets of the derivations. -/
theorem card_sepSec_le :
    (sep.filter fun it => it.2 ≠ .lo).card ≤
      keyCount * numChains + 2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) +
        (layerHeight topLayer - keptHeight topLayer) := by
  classical
  have hsub : (sep.filter fun it => it.2 ≠ .lo) ⊆ Finset.univ.image secPart := by
    rintro ⟨i, t⟩ hit
    rw [Finset.mem_filter, mem_sep] at hit
    obtain ⟨hsep, hlo⟩ := hit
    rw [Finset.mem_image]
    cases t with
    | sec j =>
      simp only [sepPart, decide_eq_true_eq] at hsep
      rcases i with (key | _ | _ | _ | _ | _ | _) | (⟨idx, κ⟩ | _ | _ | _) <;>
        simp only [Ix.secCount] at hsep <;> try omega
      · exact ⟨.inl (key, ⟨j.val, hsep⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inr ⟨j.val, hsep⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inl (idx, κ, ⟨j.val, hsep⟩)), Finset.mem_univ _, rfl⟩
    | lo => exact absurd rfl hlo
    | _ => simp [sepPart] at hsep
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, card_keyAt, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  have e : 2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) = 2 ^ totalHeight * forsTrees * 2 ^ forsHeight := by
    ring
  omega

/-- The first `n` bytes of the nodes in `sep` and the encodings are distinct nodes. -/
theorem card_sepLo_add_le :
    (sep.filter fun it => ¬ it.2 ≠ .lo).card + keyCount * 2 ^ 32 ≤ Fintype.card Ix := by
  classical
  set A := (sep.filter fun it => ¬ it.2 ≠ .lo).image Prod.fst
  set E := (Finset.univ : Finset (KeyAt × Counter)).image fun p => (Sum.inl (HNode.enc p.1 p.2) : Ix)
  have hA : A.card = (sep.filter fun it => ¬ it.2 ≠ .lo).card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, not_not] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  have hE : E.card = keyCount * 2 ^ 32 := by
    rw [Finset.card_image_of_injective _ fun x y hxy => by
      simp only [Sum.inl.injEq, HNode.enc.injEq] at hxy
      exact Prod.ext hxy.1 hxy.2]
    rw [Finset.card_univ, Fintype.card_prod, card_keyAt,
      show Fintype.card Counter = 2 ^ 32 from Fintype.card_bitVec 32]
  have hdisj : Disjoint A E := by
    rw [Finset.disjoint_left]
    intro i hiA hiE
    obtain ⟨⟨i', t⟩, hit, rfl⟩ := Finset.mem_image.mp hiA
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hiE
    rw [Finset.mem_filter, mem_sep, not_not] at hit
    obtain ⟨hsep, rfl⟩ := hit
    simp only at hp
    subst hp
    simp [sepPart, Ix.isEnc] at hsep
  have := Finset.card_union_of_disjoint hdisj
  have hle : (A ∪ E).card ≤ Fintype.card Ix := Finset.card_le_univ _
  omega

/-! ## The count -/

/-- The secrets that the derivations of a key are read for. -/
def secretCount : ℕ :=
  keyCount * numChains + 2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) +
    (layerHeight topLayer - keptHeight topLayer)

/-- **The parts in which two users are asked to differ, and the encodings, are at most the nodes of a
key and the secrets of its derivations.** -/
theorem card_sep_add_le : sep.card + keyCount * 2 ^ 32 ≤ Fintype.card Ix + secretCount := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := sep) (fun it => it.2 ≠ .lo)
  have h1 := card_sepSec_le
  have h2 := card_sepLo_add_le
  unfold secretCount
  omega

/-- A bound on the hashes of a key, counted with the secrets of its derivations. -/
def hashCount : ℕ :=
  keyCount * (2 ^ 32 + numChains * (chainLength - 1) + 3 + numChains) +
    2 ^ totalHeight * (forsTrees * (3 * 2 ^ forsHeight + 1) + 1) +
      2 * (layerHeight topLayer - keptHeight topLayer) + 1

/-- **What the bound on the tables that are not `Good` counts is at most twice the hashes of a key,
and one**: the seed collision, the parts of `sep`, and two for every encoding. -/
theorem count_le : 1 + sep.card + 2 * (Fintype.card KeyAt * 2 ^ 32) ≤ 2 * hashCount + 1 := by
  have h1 := card_sep_add_le
  have h2 := card_hnode_le
  have h3 := card_fnode_le
  have hIx : Fintype.card Ix = Fintype.card HNode + Fintype.card FNode := Fintype.card_sum
  rw [card_keyAt]
  unfold hashCount
  unfold secretCount at h1
  have e1 : keyCount * (3 + numChains * (chainLength - 1) + 2 ^ 32) =
      3 * keyCount + keyCount * (numChains * (chainLength - 1)) + keyCount * 2 ^ 32 := by ring
  have e2 : keyCount * (2 ^ 32 + numChains * (chainLength - 1) + 3 + numChains) =
      keyCount * 2 ^ 32 + keyCount * (numChains * (chainLength - 1)) + 3 * keyCount +
        keyCount * numChains := by ring
  have e3 : 2 ^ totalHeight * (forsTrees * (2 * 2 ^ forsHeight + 1) + 1) +
      2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) =
      2 ^ totalHeight * (forsTrees * (3 * 2 ^ forsHeight + 1) + 1) := by ring
  omega

/-- **The keys of height `30` have at most `2^62 + 2^58` hashes**: `3` layers, the lower two of height
`5`, and `17` FORS trees of height `10`. -/
theorem hashCount_h30 (hH : totalHeight = 30) (hd : numLayers = 3) (hl : lowerHeight = 5)
    (hk : forsTrees = 17) (ha : forsHeight = 10) : hashCount ≤ 2 ^ 62 + 2 ^ 58 := by
  have hkey : keyCount = 2 ^ 20 + 2 ^ 25 + 2 ^ 30 := by
    rw [keyCount_eq, hd, hl, hH]
    simp [Finset.sum_range_succ]
  have htop : layerHeight topLayer - keptHeight topLayer ≤ 32 :=
    (Nat.sub_le _ _).trans (layerHeight_le_32 topLayer)
  unfold hashCount
  rw [hkey, hH, hk, ha, numChains_eq, chainLength_eq]
  omega

end leanSphincs.MultiUser.Core

end
