module

public import Proof.Correctness.Cells

@[expose] public section

/-! The cells of the signer's two searches, and a signer that fails leaves a full cell: every input
of a block of `2^31` randomizers, or of the `2^32` counters of an encoding, is cached with a rejected
answer. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Correctness

open Model Transfer Rpm Rpm.Cost Signing

variable [Params]

/-! ### The cells -/

/-- A cell of search inputs: the block `hi` of `2^31` randomizers of a message under a key, or the
`2^32` counters of an encoding. -/
inductive Cell where
  | digest (P : PublicParameter) (root : Digest) (m : Message) (hi : ℕ)
  | encoding (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
      (msg : HashInput)

/-- The points of a cell. -/
def cellPoint : Cell → ℕ → HashInput
  | .digest P root m hi, j =>
      messageDigestInput P root m (BitVec.ofNat digestBits (hi * 2 ^ 31 + j))
  | .encoding P lay tree leaf msg, j => Completeness.encodeInput P lay tree leaf msg j

/-- The number of points of a cell. -/
def cellSize : Cell → ℕ
  | .digest _ _ _ hi => if hi < 2 ^ (digestBits - 31) then 2 ^ 31 else 0
  | .encoding _ _ _ _ msg => if msg.length = hashBytes then 2 ^ 32 else 0

open Classical in
/-- The weight of a point: one for a cached answer that the search rejects, none for one that it
accepts, the share of rejected answers for a point not cached. -/
noncomputable def cellGain : Cell → Option HashOutput → ℝ≥0∞
  | .digest _ _ _ _, none => landFail
  | .digest _ _ _ _, some u => if landDecode u = none then 1 else 0
  | .encoding _ _ _ _ _, none => encodeFail
  | .encoding _ _ _ _ _, some u => if TargetSum.decodeOutput u = none then 1 else 0

theorem cellSize_digest (P : PublicParameter) (root : Digest) (m : Message) {hi : ℕ}
    (h : hi < 2 ^ (digestBits - 31)) : cellSize (.digest P root m hi) = 2 ^ 31 :=
  ite_eq_left h

theorem cellSize_encoding (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {msg : HashInput} (h : msg.length = hashBytes) :
    cellSize (.encoding P lay tree leaf msg) = 2 ^ 32 :=
  ite_eq_left h

theorem cellGain_digest_of_none (P : PublicParameter) (root : Digest) (m : Message) (hi : ℕ)
    {u : HashOutput} (h : landDecode u = none) : cellGain (.digest P root m hi) (some u) = 1 :=
  ite_eq_left h

theorem cellGain_encoding_of_none (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (msg : HashInput) {u : HashOutput} (h : TargetSum.decodeOutput u = none) :
    cellGain (.encoding P lay tree leaf msg) (some u) = 1 :=
  ite_eq_left h

theorem digest_lt_of_lt_cellSize {P : PublicParameter} {root : Digest} {m : Message} {hi j : ℕ}
    (hj : j < cellSize (.digest P root m hi)) : hi < 2 ^ (digestBits - 31) ∧ j < 2 ^ 31 := by
  have hj' : j < if hi < 2 ^ (digestBits - 31) then 2 ^ 31 else 0 := hj
  split_ifs at hj' with h
  · exact ⟨h, hj'⟩
  · exact absurd hj' (Nat.not_lt_zero _)

theorem encoding_lt_of_lt_cellSize {P : PublicParameter} {lay : Layer} {tree : TreeIndex}
    {leaf : LeafIndex} {msg : HashInput} {j : ℕ}
    (hj : j < cellSize (.encoding P lay tree leaf msg)) : msg.length = hashBytes ∧ j < 2 ^ 32 := by
  have hj' : j < if msg.length = hashBytes then 2 ^ 32 else 0 := hj
  split_ifs at hj' with h
  · exact ⟨h, hj'⟩
  · exact absurd hj' (Nat.not_lt_zero _)

/-- The point of a digest cell is below `2 ^ digestBits`. -/
theorem digest_point_lt {hi j : ℕ} (hhi : hi < 2 ^ (digestBits - 31)) (hj : j < 2 ^ 31) :
    hi * 2 ^ 31 + j < 2 ^ digestBits := by
  have hdb := digestBits_eq
  have hpow : (2 : ℕ) ^ digestBits = 2 ^ (digestBits - 31) * 2 ^ 31 := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : (hi + 1) * 2 ^ 31 ≤ 2 ^ (digestBits - 31) * 2 ^ 31 := Nat.mul_le_mul_right _ hhi
  rw [hpow]
  have h2 : (hi + 1) * 2 ^ 31 = hi * 2 ^ 31 + 2 ^ 31 := by ring
  omega

/-- The points of the cells are distinct. -/
theorem cellPoint_inj (k k' : Cell) (j j' : ℕ) (hj : j < cellSize k) (hj' : j' < cellSize k')
    (h : cellPoint k j = cellPoint k' j') : k = k' ∧ j = j' := by
  have hb := hashBytes_eq
  rcases k with ⟨P, root, m, hi⟩ | ⟨P, lay, tree, leaf, msg⟩ <;>
    rcases k' with ⟨P', root', m', hi'⟩ | ⟨P', lay', tree', leaf', msg'⟩
  · obtain ⟨hhi, hj2⟩ := digest_lt_of_lt_cellSize hj
    obtain ⟨hhi', hj2'⟩ := digest_lt_of_lt_cellSize hj'
    obtain ⟨rfl, rfl, rfl, hR⟩ := Security.messageDigestInput_injective h
    have hnat := ofNat_inj_of_lt (digest_point_lt hhi hj2) (digest_point_lt hhi' hj2') hR
    have hhi_eq : hi = hi' := by omega
    subst hhi_eq
    exact ⟨rfl, by omega⟩
  · obtain ⟨hmsg', -⟩ := encoding_lt_of_lt_cellSize hj'
    have h1 := Security.messageDigestInput_length' P root m
      (BitVec.ofNat digestBits (hi * 2 ^ 31 + j))
    have h2 := length_of_mem_encodingClass (encodeInput_mem P' lay' tree' leaf' msg' hmsg' j')
    have h3 : (messageDigestInput P root m (BitVec.ofNat digestBits (hi * 2 ^ 31 + j))).length =
        (Completeness.encodeInput P' lay' tree' leaf' msg' j').length := congrArg List.length h
    omega
  · obtain ⟨hmsg, -⟩ := encoding_lt_of_lt_cellSize hj
    have h1 := Security.messageDigestInput_length' P' root' m'
      (BitVec.ofNat digestBits (hi' * 2 ^ 31 + j'))
    have h2 := length_of_mem_encodingClass (encodeInput_mem P lay tree leaf msg hmsg j)
    have h3 : (Completeness.encodeInput P lay tree leaf msg j).length =
        (messageDigestInput P' root' m' (BitVec.ofNat digestBits (hi' * 2 ^ 31 + j'))).length :=
      congrArg List.length h
    omega
  · obtain ⟨hmsg, hj2⟩ := encoding_lt_of_lt_cellSize hj
    obtain ⟨hmsg', hj2'⟩ := encoding_lt_of_lt_cellSize hj'
    have h' : tweakableHashInput P (.encoding lay tree leaf)
        (msg ++ bytesBE 4 (BitVec.ofNat counterBits j)) =
        tweakableHashInput P' (.encoding lay' tree' leaf')
          (msg' ++ bytesBE 4 (BitVec.ofNat counterBits j')) := h
    obtain ⟨hf, rfl, hpay⟩ := Security.tweakableInput_injective h'
    obtain ⟨rfl, hcc⟩ := List.append_inj hpay (by rw [hmsg, hmsg'])
    have hjj := Completeness.counter_bytes_inj hj2 hj2' hcc
    obtain ⟨rfl, rfl, hleaf, -, -⟩ := Security.treeFields_inj hf
    obtain rfl := leaf_ofNat_injective hleaf
    exact ⟨rfl, hjj⟩

/-- The mean weight of a fresh answer is at most the weight of an uncached point. -/
theorem cellGain_mean (k : Cell) :
    ∑' u, Pr{let v ← ($ᵗ HashOutput : ProbComp HashOutput)}[v = u] * cellGain k (some u) ≤
      cellGain k none := by
  have key : ∀ {β : Type} (decode : HashOutput → Option β)
      [DecidablePred fun u ↦ decode u = none],
      ∑' u, Pr{let v ← ($ᵗ HashOutput : ProbComp HashOutput)}[v = u] *
        (if decode u = none then (1 : ℝ≥0∞) else 0) = Completeness.failMass decode := by
    intro β decode _
    rw [Completeness.failMass_eq_probEvent, prEvent_eq_tsum_ite]
    refine tsum_congr fun u ↦ ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  cases k with
  | digest P root m hi =>
    simp only [cellGain]
    rw [key]
    exact failMass_landDecode
  | encoding P lay tree leaf msg =>
    simp only [cellGain]
    rw [key]
    exact failMass_decodeOutput

/-! ### A failed search -/

/-- The cache of a run holds what the cache it started from holds. -/
theorem roRun_le {α : Type} (oa : OracleComp TwoHash α) (c : Cache) {o : α × Cache}
    (ho : o ∈ support (roRun oa c)) : c ≤ o.2 :=
  le_of_mem_support_run (simulateQ (hashW shakeXofReading.cut) oa) c ho

/-- A Keccak-256 call leaves its answer in the cache. -/
theorem roRun_oracleHash_support (x : HashInput) (c : Cache) {w : HashOutput × Cache}
    (hw : w ∈ support (roRun (Concrete.oracleHash x : OracleComp TwoHash HashOutput) c)) :
    w.2 (Sum.inl x) = some w.1 := by
  have h1 : (Concrete.oracleHash x : OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl x)) := rfl
  rw [h1] at hw
  unfold roRun at hw
  rw [simulateQ_spec_query] at hw
  exact (roStep_support (hs := RoSpec HashOutput ShakeOutput) (.inl x) c
    (by rw [← run_hq]; exact hw)).2.1

/-- A failed search leaves every one of its inputs cached with a rejected answer. -/
theorem search_none_cached {β γ : Type} (inputs : ℕ → HashInput)
    (decode : HashOutput → Option β) (success : ℕ → β → OracleComp TwoHash γ) :
    ∀ (n t : ℕ) (c : Cache), ∀ o ∈ support (roRun (search inputs decode success n t) c),
      o.1 = none → ∀ i, i < n →
        ∃ u, o.2 (Sum.inl (inputs (t + i))) = some u ∧ decode u = none := by
  intro n
  induction n with
  | zero =>
    intro t c o _ _ i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro t c o ho hnone i hi
    have hsucc : search inputs decode success (n + 1) t =
        (Concrete.oracleHash (inputs t) : OracleComp TwoHash HashOutput) >>= fun u ↦
          match decode u with
          | some v => some <$> success t v
          | none => search inputs decode success n (t + 1) := rfl
    rw [hsucc, roRun_bind, mem_support_bind_iff] at ho
    obtain ⟨w, hw, ho⟩ := ho
    have hcached := roRun_oracleHash_support (inputs t) c hw
    cases hd : decode w.1 with
    | some v =>
      simp only [hd] at ho
      rw [roRun_map, support_map] at ho
      obtain ⟨o', -, rfl⟩ := ho
      cases hnone
    | none =>
      simp only [hd] at ho
      rcases i with _ | i
      · exact ⟨w.1, roRun_le _ _ ho hcached, hd⟩
      · have := ih (t + 1) w.2 o ho hnone i (by omega)
        rwa [show t + 1 + i = t + (i + 1) by omega] at this

/-- A failed search from `0` leaves every one of its inputs cached with a rejected answer. -/
theorem search_none_cached_zero {β γ : Type} (inputs : ℕ → HashInput)
    (decode : HashOutput → Option β) (success : ℕ → β → OracleComp TwoHash γ) (n : ℕ) (c : Cache)
    (o : Option γ × Cache) (ho : o ∈ support (roRun (search inputs decode success n 0) c))
    (hnone : o.1 = none) (i : ℕ) (hi : i < n) :
    ∃ u, o.2 (Sum.inl (inputs i)) = some u ∧ decode u = none := by
  have h := search_none_cached inputs decode success n 0 c o ho hnone i hi
  rwa [Nat.zero_add] at h

/-! ### A failed signature -/

/-- A cell of the cache is full. -/
def HasFullCell (c : Cache) : Prop :=
  ∃ k, Full (R₂ := ShakeOutput) cellPoint cellSize cellGain c k

/-- When the computation returns nothing, a cell of its cache is full. -/
def FailsFull {α : Type} (oa : OracleComp TwoHash (Option α)) : Prop :=
  ∀ c : Cache, ∀ o ∈ support (roRun oa c), o.1 = none → HasFullCell o.2

theorem FailsFull.pure_some {α : Type} (a : α) :
    FailsFull (pure (some a) : OracleComp TwoHash (Option α)) := by
  intro c o ho hnone
  rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  cases hnone

theorem FailsFull.bind_left {α β : Type} {oa : OracleComp TwoHash β}
    {f : β → OracleComp TwoHash (Option α)} (h : ∀ b, FailsFull (f b)) : FailsFull (oa >>= f) := by
  intro c o ho hnone
  rw [roRun_bind, mem_support_bind_iff] at ho
  obtain ⟨w, -, ho⟩ := ho
  exact h w.1 w.2 o ho hnone

theorem FailsFull.bind_option {α β : Type} {oa : OracleComp TwoHash (Option β)}
    {f : Option β → OracleComp TwoHash (Option α)} (h₁ : FailsFull oa)
    (hnone : f none = pure none) (h₂ : ∀ b, FailsFull (f (some b))) : FailsFull (oa >>= f) := by
  intro c o ho hn
  rw [roRun_bind, mem_support_bind_iff] at ho
  obtain ⟨w, hw, ho⟩ := ho
  rcases hw1 : w.1 with _ | b
  · rw [hw1, hnone, roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact h₁ c w hw hw1
  · rw [hw1] at ho
    exact h₂ b w.2 o ho hn

/-- A block of `2^31` randomizers lies in the `2^32` randomizers from `R` on. -/
theorem exists_offset {w : ℕ} (hw : w = 160) (R : BitVec w) (j : ℕ) (hj : j < 2 ^ 31) :
    ∃ t < 2 ^ 32, R + BitVec.ofNat w t =
      BitVec.ofNat w (((R.toNat / 2 ^ 31 + 1) % 2 ^ (w - 31)) * 2 ^ 31 + j) := by
  subst hw
  refine ⟨2 ^ 31 - R.toNat % 2 ^ 31 + j, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hR := R.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  norm_num at hR ⊢
  omega

/-- A failed randomizer search fills a block of randomizers. -/
theorem failsFull_signDigestLoop (sk : Seeded.SecretKey) (m : Message) (base : Randomness) :
    FailsFull (Seeded.signDigestLoop sk m digestAttemptLimit base :
      OracleComp TwoHash (Option (Randomness × Index))) := by
  classical
  intro c o ho hnone
  rw [signDigestLoop_eq_search] at ho
  have hall := search_none_cached _ _ _ digestAttemptLimit 0 c o ho hnone
  have hpos : (0 : ℕ) < 2 ^ (digestBits - 31) := Nat.two_pow_pos _
  have hhi : (base.toNat / 2 ^ 31 + 1) % 2 ^ (digestBits - 31) < 2 ^ (digestBits - 31) :=
    Nat.mod_lt _ hpos
  refine ⟨.digest sk.parameter sk.root m ((base.toNat / 2 ^ 31 + 1) % 2 ^ (digestBits - 31)),
    by rw [cellSize_digest _ _ _ hhi]; exact Nat.two_pow_pos 31, fun j hj ↦ ?_⟩
  obtain ⟨-, hj2⟩ := digest_lt_of_lt_cellSize hj
  obtain ⟨t, ht, hEq⟩ := exists_offset digestBits_eq base j hj2
  obtain ⟨u, hu, hdec⟩ := hall t ht
  have hpt : cellPoint (.digest sk.parameter sk.root m
      ((base.toNat / 2 ^ 31 + 1) % 2 ^ (digestBits - 31))) j = digestInputs sk m base (0 + t) := by
    simp only [cellPoint, digestInputs, zero_add, hEq]
  rw [hpt, hu, cellGain_digest_of_none _ _ _ _ hdec]
  exact ⟨Option.some_ne_none u, le_rfl⟩

/-- A failed counter search fills the counters of its encoding. -/
theorem failsFull_otsSignFrom (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (msg : HashInput) (hmsg : msg.length = hashBytes) :
    FailsFull (Seeded.otsSignFrom P lay tree leaf seed msg encodingAttemptLimit 0 :
      OracleComp TwoHash (Option (Counter × (ChainIndex → Digest)))) := by
  classical
  rw [otsSignFrom_eq_search]
  intro c o ho hnone
  have hall := search_none_cached_zero (Completeness.encodeInput P lay tree leaf msg)
    (fun u ↦ TargetSum.decodeOutput u) (otsOpen P lay tree leaf seed) encodingAttemptLimit c o ho
    hnone
  have hsize : 0 < cellSize (.encoding P lay tree leaf msg) := by
    rw [cellSize_encoding _ _ _ _ hmsg]
    exact Nat.two_pow_pos 32
  refine ⟨.encoding P lay tree leaf msg, hsize, fun j hj ↦ ?_⟩
  obtain ⟨-, hj2⟩ := encoding_lt_of_lt_cellSize hj
  obtain ⟨u, hu, hdec⟩ := hall j hj2
  have hu' : o.2 (Sum.inl (cellPoint (.encoding P lay tree leaf msg) j)) = some u := hu
  rw [hu', cellGain_encoding_of_none _ _ _ _ _ hdec]
  exact ⟨Option.some_ne_none u, le_rfl⟩

theorem failsFull_signLayer (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    FailsFull (Seeded.signLayer sk index lay :
      OracleComp TwoHash (Option (LayerSignature lay))) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.otsSign
  dsimp only
  generalize Concrete.treeIndexAt index lay = tree
  generalize Concrete.leafIndexAt index lay = leaf
  rw [keyMessage_bind_fixLength]
  refine FailsFull.bind_left fun message ↦ ?_
  refine FailsFull.bind_option
    (failsFull_otsSignFrom _ lay tree leaf _ _ (fixLength_length message)) rfl fun b ↦ ?_
  obtain ⟨counter, values⟩ := b
  exact FailsFull.bind_left fun path ↦ FailsFull.pure_some _

theorem failsFull_sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    (comp : (i : Fin n) → OracleComp TwoHash (Option (α i))),
    (∀ i, FailsFull (comp i)) → FailsFull (Concrete.sequenceDep comp)
  | 0, _, _, _ => by
      unfold Concrete.sequenceDep
      exact FailsFull.pure_some _
  | n + 1, α, comp, h => by
      unfold Concrete.sequenceDep
      refine FailsFull.bind_option (h 0) rfl fun head ↦ ?_
      refine FailsFull.bind_option
        (failsFull_sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) fun i ↦ h i.succ)
        rfl fun tail ↦ ?_
      exact FailsFull.pure_some _

/-- A signer that returns nothing leaves a full cell. -/
theorem failsFull_sign (sk : Seeded.SecretKey) (message : Message) :
    FailsFull (Seeded.sign sk message : OracleComp TwoHash (Option Signature)) := by
  unfold Seeded.sign Concrete.sequenceLayers
  refine FailsFull.bind_left fun base ↦ ?_
  refine FailsFull.bind_option (failsFull_signDigestLoop sk message base) rfl fun found ↦ ?_
  obtain ⟨randomness, idx⟩ := found
  refine FailsFull.bind_left fun digest ↦ FailsFull.bind_left fun opening ↦ ?_
  refine FailsFull.bind_option
    (failsFull_sequenceDep _ fun lay ↦ failsFull_signLayer sk _ lay) rfl fun layers ↦ ?_
  exact FailsFull.pure_some _

end leanSphincs.Correctness
