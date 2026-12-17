module

public import Proof.Qrom.Assembly.JudgeMerkle
public import Proof.Qrom.Assembly.UnsignedRegister

@[expose] public section

/-! # Top-down reading of a WOTS+C leaf against the reference labels

* `chain_td`: a chain walk ending at the label of a step is a hit of `BadH`, or starts at the
  expected input of its first step (`chainIn`: the secret at step `0`, the label of the step below
  otherwise), at an installed first cell, with every read answering as `fG`.
* `leaf_td`: a leaf hash answering the label of its leaf is a hit, or hashes the labels of the last
  chain steps at an installed cell.
* `ots_td`: a recovered WOTS+C leaf equal to the label of its leaf position is a hit, or signs the
  key's reference message `msgK` with the counter and word of its static selection, every chain value
  being the expected input at the selected digit. Installed chain cells of a key lie at or above the
  selected digit (`hCh`), so the sum constraint forces the selected word; a different encoding input
  with that word hits its static encoding target, off the static trial cells (`hcohit`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment

variable [Params] [ShakeTable]

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

/-- The expected input of chain step `j`: the secret at `0`, the label of step `j - 1` above. -/
noncomputable def chainIn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (i : ChainIndex)
    (j : ℕ) : Digest :=
  if j = 0 then ots lay tree leaf i else
    if h : j - 1 < chainLength - 1 then lbl sur v (.chain lay tree leaf i ⟨j - 1, h⟩) else 0

theorem slots_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (i : ChainIndex)
    (j : ChainStep) :
    canonicalGraphSlots ots fts (labels sur v) (.chain lay tree leaf i j) =
      [chainIn ots sur v lay tree leaf i j.val] := by
  unfold canonicalGraphSlots chainIn
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hj : j.val - 1 < chainLength - 1 := by have := j.isLt; omega
    simp only [h0, ite_false, dite_eq_left hj, Position.children, dite_eq_left (Nat.pos_of_ne_zero h0),
      List.map_cons, List.map_nil, lbl]

theorem flatMap_single (a : Digest) : [a].flatMap (bytesLE hashBytes) = bytesLE hashBytes a := by
  erw [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mem_seqFin {α : Type} (f : QueryImpl HashSpec Id) :
    ∀ {n : Nat} (computation : Fin n → OracleComp HashSpec α) {input : HashInput},
      input ∈ queriedInputs f (sequenceFin computation) →
        ∃ index, input ∈ queriedInputs f (computation index)
  | 0, computation, input, h => by
      rw [sequenceFin, queriedInputs_pure] at h
      exact absurd h List.not_mem_nil
  | n + 1, computation, input, h => by
      rw [sequenceFin, queriedInputs_bind, List.mem_append] at h
      rcases h with h0 | hrest
      · exact ⟨0, h0⟩
      · rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hrest
        obtain ⟨index, hindex⟩ := mem_seqFin f (fun index : Fin n ↦ computation index.succ) hrest
        exact ⟨index.succ, hindex⟩

variable {P ots fts sur v} {M : Type} {hard : Address → Prop} {tr : List HashInput}
  {root : Digest} {S : KeptDisclosures} {ex : Address → Prop} {sel : SelMem}
  {static : Address → Prop}

/-- **Top-down chain walk.** -/
theorem chain_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
    (i : ChainIndex) (start : ℕ) (value : Digest) :
    ∀ steps, start + steps ≤ chainLength - 1 →
      Chain.walkValue fA P lay tree leaf i start value steps =
        chainIn ots sur v lay tree leaf i (start + steps) →
      (∀ x ∈ queriedInputs fA (chainWalk P lay tree leaf i start steps value), Held tr s fA x) →
      s ∈ BadH P ots fts sur v root S ex sel hard static ∨
        (value = chainIn ots sur v lay tree leaf i start ∧
          (0 < steps → ∃ h : start < chainLength - 1,
            hard (cell P ots fts sur ⟨.chain lay tree leaf i ⟨start, h⟩, hKA⟩ v)) ∧
          ∀ x ∈ queriedInputs fA (chainWalk P lay tree leaf i start steps value), fA x = fG x) := by
  intro steps
  induction steps with
  | zero =>
    intro _ hval _
    refine Or.inr ⟨by simpa [Chain.walkValue, chainWalk] using hval, fun h ↦ absurd h (lt_irrefl 0),
      fun x hx ↦ ?_⟩
    simp [chainWalk] at hx
  | succ k ih =>
    intro hrange hval hheld
    have hk : start + k < chainLength - 1 := by omega
    have hmem := Chain.chainWalk_query_mem fA P lay tree leaf i start (k + 1) value k
      (Nat.lt_succ_self k) hk
    obtain ⟨-, hl, h128, y, hy, hfy⟩ := hheld _ hmem
    rw [Chain.walkValue_succ fA P lay tree leaf i start value k hk, hfy] at hval
    have hval' : truncateHash (out y) =
        truncateHash (labels sur v (.chain lay tree leaf i ⟨start + k, hk⟩)) := by
      rw [hval, chainIn, ite_eq_right (by omega), dite_eq_left (by omega)]
      rfl
    rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
        (static := static) s (.chain lay tree leaf i ⟨start + k, hk⟩) _
        (by erw [bytesLE_length]; omega) hl hy hval' (Or.inl hKA) with hbad | ⟨ht, hcan, hhw⟩
    · exact Or.inl hbad
    have hpl := payload_eq_of_input ht hcan
    rw [slots_chain, flatMap_single] at hpl
    have hprev := bytesLE_injective hpl
    have hheldk : ∀ x ∈ queriedInputs fA (chainWalk P lay tree leaf i start k value),
        Held tr s fA x := fun x hx ↦ hheld x (by
      rw [chainWalk, queriedInputs_bind, List.mem_append]; exact Or.inl hx)
    rcases ih (by omega) hprev hheldk with hbad | ⟨hv, hfirst, hagree⟩
    · exact Or.inl hbad
    refine Or.inr ⟨hv, fun _ ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨hk, hhw⟩
      · exact hfirst hkpos
    · rw [chainWalk, queriedInputs_bind, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hagree x hx
      · rw [dite_eq_left hk, queriedInputs_tweakableHash, List.mem_singleton] at hx
        subst hx
        exact agree_of_canonical hW (hheld _ hmem) (t := ⟨_, ht⟩) hcan hhw

/-- **Top-down leaf hash.** -/
theorem leaf_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
    (endpoints : ChainIndex → Digest)
    (hval : evalWithAnswerFn fA (leafHash P lay tree leaf endpoints) =
      lbl sur v (.leaf lay tree leaf))
    (hheld : Held tr s fA (tweakableHashInput P (.leaf lay tree leaf) (leafPayload endpoints))) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      ((∀ i, endpoints i = lbl sur v (.chain lay tree leaf i Position.lastChainStep)) ∧
        fA (tweakableHashInput P (.leaf lay tree leaf) (leafPayload endpoints)) =
          fG (tweakableHashInput P (.leaf lay tree leaf) (leafPayload endpoints))) := by
  obtain ⟨hm, hl, h128, y, hy, hfy⟩ := hheld
  rw [leafHash, Completeness.eval_tweakableHash, hfy] at hval
  have hplen : (leafPayload endpoints).length ≠ 2 * hashBytes + 38 := by
    rw [leafPayload, flatMap_digests_length, List.length_ofFn, numChains_eq, hashBytes_eq]; omega
  rcases step_hit (root := root) (S := S) (ex := ex) (sel := sel) (hard := hard)
      (static := static) s (.leaf lay tree leaf) _ hplen hl hy hval (Or.inl hKA) with
    hbad | ⟨ht, hcan, hhw⟩
  · exact Or.inl hbad
  have hpl := payload_eq_of_input ht hcan
  have hslots : canonicalGraphSlots ots fts (labels sur v) (.leaf lay tree leaf) =
      List.ofFn fun i : ChainIndex ↦ lbl sur v (.chain lay tree leaf i Position.lastChainStep) := by
    simp only [canonicalGraphSlots, Position.children, List.map_ofFn]
    rfl
  rw [hslots] at hpl
  refine Or.inr ⟨fun i ↦ congrFun (Wots.leafPayload_injective hpl) i, ?_⟩
  exact agree_of_canonical hW ⟨hm, hl, h128, y, hy, hfy⟩ (t := ⟨_, ht⟩) hcan hhw

theorem eq_of_le_of_valid {a b : Encoding} (ha : TargetSum.Valid a) (hb : TargetSum.Valid b)
    (h : ∀ i, (a i).val ≤ (b i).val) : a = b := by
  have hs : ∑ i, (a i).val = ∑ i, (b i).val := ha.trans hb.symm
  have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hs
  funext i
  exact Fin.ext (this i (Finset.mem_univ i))

theorem chainIn_last (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (i : ChainIndex) :
    chainIn ots sur v lay tree leaf i (chainLength - 1) =
      lbl sur v (.chain lay tree leaf i Position.lastChainStep) := by
  have h2 := two_le_chainLength
  rw [chainIn, ite_eq_right (by omega), dite_eq_left (by omega)]
  congr 2

/-- **Top-down WOTS+C leaf.** A recovered leaf equal to the label of the leaf position is a hit, or
its message is the key's reference message `msgK`, every read answering as `fG`. -/
theorem ots_td (s : RomReg Address DigestResponse M) (fA fG : QueryImpl HashSpec Id)
    (G : Address → DigestResponse) (hW : JWorld P ots fts sur v hard tr s fG G)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
    (msg : HashInput) (hmsg : msg.length = hashBytes) (counter : Counter)
    (values : ChainIndex → Digest) (msgK : HashInput) (hmK : msgK.length = hashBytes)
    (hsel : sel (lay, tree, leaf) = honestSel P fG (lay, tree, leaf) msgK)
    (hCh : ∀ (i : ChainIndex) (j : ChainStep),
      hard (cell P ots fts sur ⟨.chain lay tree leaf i j, hKA⟩ v) →
        ∃ pr, ReferenceChoice.selection fG P lay tree leaf msgK = some pr ∧ (pr.2 i).val ≤ j.val)
    (hcohit : ∀ x ∈ tr, static (address x) → ∀ y, unionH s (address x) = some y →
      y ∉ encTgt P sel (address x))
    (hleaf : evalWithAnswerFn fA (otsLeaf P lay tree leaf msg counter values) =
      some (lbl sur v (.leaf lay tree leaf)))
    (hheld : ∀ x ∈ queriedInputs fA (otsLeaf P lay tree leaf msg counter values), Held tr s fA x) :
    s ∈ BadH P ots fts sur v root S ex sel hard static ∨
      (msg = msgK ∧ ∀ x ∈ queriedInputs fA (otsLeaf P lay tree leaf msg counter values),
        fA x = fG x) := by
  by_cases hb : s ∈ BadH P ots fts sur v root S ex sel hard static
  · exact Or.inl hb
  right
  cases henc : evalWithAnswerFn fA (encode P lay tree leaf msg counter :
      OracleComp HashSpec (Option Encoding)) with
  | none =>
    simp only [otsLeaf, evalWithAnswerFn_bind, henc] at hleaf
    cases hleaf
  | some enc =>
  let endpoints := fun i ↦ evalWithAnswerFn fA (recoverChain P lay tree leaf i (enc i) (values i))
  have heval : evalWithAnswerFn fA (leafHash P lay tree leaf endpoints) =
      lbl sur v (.leaf lay tree leaf) := by
    simpa only [otsLeaf, evalWithAnswerFn_bind, henc, Completeness.eval_sequenceFin,
      evalWithAnswerFn_pure, Option.some.injEq, endpoints] using hleaf
  have hrun : ContainsRun fA (queriedInputs fA (otsLeaf P lay tree leaf msg counter values))
      (otsLeaf P lay tree leaf msg counter values) := fun _ h ↦ h
  have hleafmem := Wots.otsLeaf_leaf_query_mem fA P lay tree leaf msg counter values enc henc
  have hL := (leaf_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA fG G
    hW lay tree leaf hKA endpoints heval (hheld _ hleafmem)).resolve_left hb
  have hC : ∀ i, values i = chainIn ots sur v lay tree leaf i (enc i).val ∧
      ((enc i).val < chainLength - 1 → ∃ h : (enc i).val < chainLength - 1,
        hard (cell P ots fts sur ⟨.chain lay tree leaf i ⟨(enc i).val, h⟩, hKA⟩ v)) ∧
      ∀ x ∈ queriedInputs fA (recoverChain P lay tree leaf i (enc i) (values i)), fA x = fG x := by
    intro i
    have hdig := (enc i).isLt
    have hc := Wots.otsLeaf_chain_run fA P lay tree leaf msg counter values enc _ henc hrun i
    have hT := (chain_td (root := root) (S := S) (ex := ex) (sel := sel) (static := static) s fA
      fG G hW lay tree leaf hKA i (enc i).val (values i) (chainLength - 1 - (enc i).val)
      (by omega) (by
        rw [show (enc i).val + (chainLength - 1 - (enc i).val) = chainLength - 1 by omega,
          chainIn_last]
        exact hL.1 i)
      (fun x hx ↦ hheld x (hc x hx))).resolve_left hb
    exact ⟨hT.1, fun h ↦ hT.2.1 (by omega), hT.2.2⟩
  have hvalid := EncodingCode.decode_valid (Wots.decode_of_encode fA P lay tree leaf msg counter
    enc henc)
  obtain ⟨i0, hi0⟩ := exists_digit_lt hvalid
  obtain ⟨h0, hhw0⟩ := (hC i0).2.1 hi0
  obtain ⟨pr, hpr, -⟩ := hCh i0 _ hhw0
  have hle : ∀ i, (pr.2 i).val ≤ (enc i).val := fun i ↦ by
    by_cases hi : (enc i).val < chainLength - 1
    · obtain ⟨h, hhw⟩ := (hC i).2.1 hi
      obtain ⟨pr', hpr', hle'⟩ := hCh i _ hhw
      rw [hpr] at hpr'
      cases hpr'
      exact hle'
    · have := (pr.2 i).isLt
      omega
  have hprv : TargetSum.Valid pr.2 := by
    have := ReferenceChoice.word_valid fG P lay tree leaf msgK
    rwa [ReferenceChoice.word_of_some fG P lay tree leaf msgK pr.1 pr.2 hpr] at this
  have henc' : enc = pr.2 := (eq_of_le_of_valid hprv hvalid hle).symm
  have hencmem : Wots.encodingInput P lay tree leaf msg counter ∈
      queriedInputs fA (otsLeaf P lay tree leaf msg counter values) := by
    rw [otsLeaf]
    exact queriedInputs_mono_bind_left fA _ _ (Wots.encode_query_mem fA P lay tree leaf msg counter)
  obtain ⟨hetr, hel, he128, y, hy, hfy⟩ := hheld _ hencmem
  have hlen66 : (Wots.encodingInput P lay tree leaf msg counter).length = 66 :=
    length_encInput P (lay, tree, leaf) counter hmsg
  have hagreeE : fA (Wots.encodingInput P lay tree leaf msg counter) =
      fG (Wots.encodingInput P lay tree leaf msg counter) :=
    agree_of_held hW (hheld _ hencmem) fun t ht ↦ absurd ht.symm
      (cell_ne_address (x := Wots.encodingInput P lay tree leaf msg counter) (by omega)
        (fun k ↦ by omega) t v)
  have hmsgeq : msg = msgK := by
    by_contra hne
    have hxe : Wots.encodingInput P lay tree leaf msg counter ≠
        Wots.encodingInput P lay tree leaf msgK pr.1 := fun he ↦
      hne (Wots.encodingInput_injective P lay tree leaf he).1
    have hyT : y ∈ encTgt P sel (address (Wots.encodingInput P lay tree leaf msg counter)) := by
      refine ⟨(lay, tree, leaf), ⟨msg, counter, hmsg, rfl⟩, ?_⟩
      have haddr : address (Wots.encodingInput P lay tree leaf msg counter) ≠
          address (Wots.encodingInput P lay tree leaf msgK pr.1) := fun he ↦
        hxe (address_inj (by omega)
          ((length_encInput P (lay, tree, leaf) pr.1 hmK).le.trans (by norm_num)) he)
      unfold encDigest
      rw [hsel, honestSel, hpr]
      simp only [Option.map_some, haddr, ite_false]
      rw [← henc', ← Completeness.truncateHash_of_decode (Wots.decode_of_encode fA P lay tree leaf
        msg counter enc henc), hfy]
    by_cases hst : static (address (Wots.encodingInput P lay tree leaf msg counter))
    · exact hcohit _ hetr hst y hy hyT
    · exact hb (mem_badH_of_enc hy hst hyT)
  refine ⟨hmsgeq, fun x hx ↦ ?_⟩
  rw [otsLeaf, queriedInputs_bind, List.mem_append] at hx
  rcases hx with hx | hx
  · rw [queriedInputs_encode, List.mem_singleton] at hx
    rw [hx]
    exact hagreeE
  · rw [henc] at hx
    dsimp only at hx
    rw [queriedInputs_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := mem_seqFin fA _ hx
      exact (hC i).2.2 x hi
    · rw [queriedInputs_bind, List.mem_append, Completeness.eval_sequenceFin] at hx
      rcases hx with hx | hx
      · rw [leafHash, queriedInputs_tweakableHash, List.mem_singleton] at hx
        subst hx
        exact hL.2
      · simp at hx

end leanSphincs.QuantumGame.Qrom.Assembly

end
