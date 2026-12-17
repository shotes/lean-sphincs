module

public import Proof.Qrom.Assembly.EventVerify
public import Proof.Spec.BridgeVerify
public import Proof.Classification.Signature
public import Proof.Scheme.Domains
public import Proof.Rpm.TwoHashes
public import Proof.Quantum.Sponge.Assembly.Collision

@[expose] public section

/-! # The reads of the byte verifier are the typed verifier's trace

`verifyOC` reads the digest oracle `H` once per Keccak-256 call of the byte verifier, at the address
of the input (`EventVerify.lean`). Run with the fixed answers `H` (`Quantum.Sponge.logRun`, the
run that the classical reads of `withReads` record at a database holding `H`), its read log is
the typed verifier's query trace under `readFn H` (the cell of the input's address, read as a
256-bit output), mapped to addresses, call for call and in order (`reads_verify`).

The bridge is a simulation of the two programs, component by component (`Reads`): the FORS openings
(`reads_forsRecover`), the WOTS+C keys (`reads_otsLeaf`), the chains (`reads_chain`), the trees
(`reads_treeFold`), the digest (`reads_messageDigest`) and the three layers (`reads_layer`). At each
bind the two continuations are run at related values; the values are those of the fixed-function
bridge `Spec.verify_bridge_of_shape`. Neither verifier skips or adds a call: the typed verifier's
guards (`chainWalk` past the chain end, `forsFold` above the FORS height, `verifyLayers` above the
top layer) are never taken, and both stop at the same failed encoding.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec leanSphincs.Security QuantumBridge _root_.Quantum.Sponge

variable [Params]

/-! ### Two programs with the same reads -/

section Reads

variable (H : Digests)

/-- The digest oracle as a typed Keccak-256: the cell at the address of the input. -/
def readFn : QueryImpl HashSpec Id := fun x ↦ (bitsEquiv 256).symm (H (address x))

/-- The byte hashes of the digest oracle, with a SHAKE256 that the verifier never calls. -/
def readHashesId : Hashes Id where
  keccak256 := publicH H
  shake256 _ l := (bytesLE shakeBytes (0 : ShakeOutput)).take l

theorem hashesAgree_readHashesId : HashesAgree (readHashesId H) (readFn H) fun _ ↦ 0 :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem lifts_readHashesId (x : Bytes) :
    Lifts (answer H) (readHashes.keccak256 x) ((readHashesId H).keccak256 x) :=
  lifts_readHashes H x

/-- Evaluating typed computations at `readFn H`, as a morphism of the scheme. -/
abbrev evalHom := Rpm.tableEvalHom (readFn H) fun _ ↦ 0

theorem eval_eq_map {α : Type} (x : OracleComp HashSpec α) :
    evalWithAnswerFn (readFn H) x = @Natural.SchemeHom.map _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩)
      (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H) _ x :=
  rfl

/-- **Same reads**: run with the answers `H`, the byte program `Y` reads exactly the addresses of
the inputs that the typed program `X` queries under `readFn H`, in order. -/
def Reads {α β : Type} (X : OracleComp HashSpec α) (Y : OracleComp RSpec β) : Prop :=
  (logRun H Y).2.map Sigma.fst = (queriedInputs (readFn H) X).map address

/-- The value of the logged run is the run with the answers `H`. -/
theorem logRun_fst {β : Type} (Y : OracleComp RSpec β) :
    (logRun H Y).1 = simulateQ (answer H) Y := by
  induction Y using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind t k ih =>
    rw [logRun_query_bind, simulateQ_bind, simulateQ_spec_query]
    exact ih _

variable {H}

theorem reads_bind {α β γ δ : Type} {X : OracleComp HashSpec α} {Y : OracleComp RSpec β}
    {k : α → OracleComp HashSpec γ} {k' : β → OracleComp RSpec δ} (h : Reads H X Y)
    (hk : Reads H (k (evalWithAnswerFn (readFn H) X)) (k' (simulateQ (answer H) Y))) :
    Reads H (X >>= k) (Y >>= k') := by
  unfold Reads at *
  simp only [logRun_bind, queriedInputs_bind, List.map_append, logRun_fst]
  rw [h, hk]

theorem reads_pure {α β : Type} (a : α) (b : β) :
    Reads H (pure a : OracleComp HashSpec α) (pure b : OracleComp RSpec β) := by
  simp [Reads, logRun_pure]

theorem reads_map {α β γ δ : Type} {X : OracleComp HashSpec α} {Y : OracleComp RSpec β}
    (h : Reads H X Y) (g : α → γ) (g' : β → δ) : Reads H (g <$> X) (g' <$> Y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact reads_bind h (reads_pure _ _)

/-- `sequenceFin` and `mapM` over the list of the same `n` steps. -/
theorem reads_sequenceFin {α β γ : Type} : ∀ (n : ℕ) (X : Fin n → OracleComp HashSpec α)
    (g : γ → OracleComp RSpec β) (c : Fin n → γ), (∀ i, Reads H (X i) (g (c i))) →
    Reads H (Concrete.sequenceFin X) ((List.ofFn c).mapM g)
  | 0, X, g, c, _ => by
    rw [Concrete.sequenceFin, List.ofFn_zero, List.mapM_nil]
    exact reads_pure _ _
  | n + 1, X, g, c, h => by
    rw [Concrete.sequenceFin, List.ofFn_succ, List.mapM_cons]
    exact reads_bind (h 0)
      (reads_bind (reads_sequenceFin n _ g _ fun i ↦ h i.succ) (reads_pure _ _))

end Reads

/-! ### The tweakable hash, the encoding and the chains -/

section Steps

variable {H : Digests}

theorem reads_th (P : PublicParameter) (d : HashDomain) (x : Bytes) :
    Reads H (Concrete.tweakableHash P d x : OracleComp HashSpec Digest)
      (Gen.th readHashes (bytesLE hashBytes P) (tweakBytes d) x) := by
  simp only [Reads, queriedInputs_tweakableHash, Gen.th, readHashes, logRun_map, logRun_query]
  rfl

theorem reads_encode (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (M : HashInput) (counter : Counter) :
    Reads H (Concrete.encode P lay tree leaf M counter : OracleComp HashSpec (Option Encoding))
      (Gen.digits readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M
        (bytesBE 4 counter)) := by
  simp only [Reads, queriedInputs_encode, Gen.digits, readHashes, logRun_bind, logRun_map,
    logRun_query, logRun_pure, List.append_nil, adrs_encoding]
  simp [tweakableHashInput, List.append_assoc]

omit [Params] in
/-- `chain` to one more step. -/
theorem chain_succ {F : Type → Type} [Monad F] [LawfulMonad F] (G : Hashes F) (P : Bytes)
    (layer tree leaf i : ℕ) (value : Bytes) (start steps : ℕ) :
    Gen.chain G P layer tree leaf i value start (start + (steps + 1)) =
      Gen.chain G P layer tree leaf i value start (start + steps) >>= fun v ↦
        Gen.th G P (adrs layer tree CHAIN leaf i (start + steps)) v := by
  unfold Gen.chain
  rw [show start + (steps + 1) - start = steps + 1 by omega,
    show start + steps - start = steps by omega, List.range'_concat, List.foldlM_append,
    Nat.one_mul]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]

theorem reads_chain (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (c : ChainIndex) (value : Digest) (start : ℕ) : ∀ steps, start + steps ≤ chainLength - 1 →
    Reads H (Concrete.chainWalk P lay tree leaf c start steps value : OracleComp HashSpec Digest)
      (Gen.chain readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val c.val
        (bytesLE hashBytes value) start (start + steps))
  | 0, _ => by
    simp only [Gen.chain, Nat.add_zero, Nat.sub_self, List.range'_zero, List.foldlM_nil,
      Concrete.chainWalk]
    exact reads_pure _ _
  | steps + 1, h => by
    have hlt : start + steps < chainLength - 1 := by omega
    rw [chain_succ, Concrete.chainWalk]
    refine reads_bind (reads_chain P lay tree leaf c value start steps (by omega)) ?_
    have hv : simulateQ (answer H) (Gen.chain readHashes (bytesLE hashBytes P) (layerAddress lay)
        tree.val leaf.val c.val (bytesLE hashBytes value) start (start + steps)) =
        bytesLE hashBytes (evalWithAnswerFn (readFn H)
          (Concrete.chainWalk P lay tree leaf c start steps value : OracleComp HashSpec Digest)) :=
      Eq.trans (Assembly.lifts_chain readHashes (readHashesId H) (lifts_readHashesId H) _ _ _ _ _ _
          _ _)
        ((chain_bridge (hashesAgree_readHashesId H) P lay tree leaf c value start steps
          (by omega)).trans
          (congrArg _ ((@Natural.SchemeHom.map_chainWalk _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) P lay tree leaf c start steps value).symm))
    rw [hv, dite_eq_left hlt]
    have := reads_th (H := H) P (.chain lay tree leaf c ⟨start + steps, hlt⟩)
      (bytesLE hashBytes (evalWithAnswerFn (readFn H)
        (Concrete.chainWalk P lay tree leaf c start steps value : OracleComp HashSpec Digest)))
    rw [← adrs_chain] at this
    exact this

/-- A chain from `start` to `stop`. -/
theorem reads_chain_stop (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (c : ChainIndex) (value : Digest) (start stop : ℕ) (hle : start ≤ stop)
    (hstop : stop ≤ chainLength - 1) :
    Reads H (Concrete.chainWalk P lay tree leaf c start (stop - start) value :
        OracleComp HashSpec Digest)
      (Gen.chain readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val c.val
        (bytesLE hashBytes value) start stop) := by
  have h := reads_chain (H := H) P lay tree leaf c value start (stop - start) (by omega)
  rwa [Nat.add_sub_cancel' hle] at h

omit [Params] in
theorem zipIdx_ofFn {α : Type} {n : ℕ} (g : Fin n → α) :
    (List.ofFn g).zipIdx = List.ofFn fun i ↦ (g i, i.val) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- **The WOTS+C key from a signature** reads as the typed `otsLeaf`. -/
theorem reads_otsLeaf (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (M : HashInput) (counter : Counter) (values : ChainIndex → Digest) :
    Reads H (Concrete.otsLeaf P lay tree leaf M counter values :
        OracleComp HashSpec (Option Digest))
      (Gen.wotsPkFromSig readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M
        (bytesBE 4 counter ++ (List.ofFn values).flatMap (bytesLE hashBytes))) := by
  unfold Concrete.otsLeaf Gen.wotsPkFromSig
  rw [List.take_left' (bytesBE_length 4 counter), List.drop_left' (bytesBE_length 4 counter),
    chunks_digests, zipIdx_ofFn]
  refine reads_bind (reads_encode P lay tree leaf M counter) ?_
  set u := readFn H (tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 counter))
    with hu
  have he : evalWithAnswerFn (readFn H) (Concrete.encode P lay tree leaf M counter :
      OracleComp HashSpec (Option Encoding)) = TargetSum.decodeOutput u :=
    (@Natural.SchemeHom.map_encode _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) P lay tree leaf M counter
  have hd : simulateQ (answer H) (Gen.digits readHashes (bytesLE hashBytes P) (layerAddress lay)
      tree.val leaf.val M (bytesBE 4 counter)) =
      List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val :=
    Eq.trans (Assembly.lifts_digits readHashes (readHashesId H) (lifts_readHashesId H) _ _ _ _ _ _)
      (digits_bridge (hashesAgree_readHashesId H) P lay tree leaf M counter)
  dsimp only
  rw [he, hd]
  by_cases hv : TargetSum.Valid (TargetSum.outputEncoding u)
  · rw [ite_eq_right (not_not.mpr ((digits_sum u).mpr hv)), TargetSum.decodeOutput, ite_eq_left hv]
    dsimp only
    have hw : W - 1 = chainLength - 1 := by rw [chainLength_eq]; rfl
    refine reads_bind (reads_sequenceFin _ _ _ _ fun i ↦ ?_) ?_
    · dsimp only
      rw [getD_ofFn (fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val) i, hw]
      exact reads_chain_stop P lay tree leaf i (values i) _ _
        (by have := (TargetSum.outputEncoding u i).isLt; omega) le_rfl
    · have hE : evalWithAnswerFn (readFn H) (Concrete.sequenceFin fun i : ChainIndex ↦
          (Concrete.recoverChain P lay tree leaf i (TargetSum.outputEncoding u i) (values i) :
            OracleComp HashSpec Digest)) = fun i ↦
          @Concrete.recoverChain _ Id _ (Rpm.idHash (readFn H)) P lay tree leaf i
            (TargetSum.outputEncoding u i) (values i) := by
        rw [eval_eq_map]
        rw [(@Natural.SchemeHom.map_sequenceFin _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)), sequenceFin_id]
        funext i
        exact (@Natural.SchemeHom.map_chainWalk _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) _ _ _ _ _ _ _ _
      have hS : simulateQ (answer H) ((List.ofFn fun i : ChainIndex ↦
          (encDigest (values i), i.val)).mapM fun p : Bytes × ℕ ↦
            Gen.chain readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val p.2 p.1
              ((List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val).getD p.2 0)
              (W - 1)) =
          List.ofFn fun i : ChainIndex ↦ encDigest (@Concrete.recoverChain _ Id _
            (Rpm.idHash (readFn H)) P lay tree leaf i (TargetSum.outputEncoding u i)
              (values i)) := by
        refine Eq.trans (Lifts.mapM (g := fun p : Bytes × ℕ ↦ Gen.chain (readHashesId H)
          (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val p.2 p.1
          ((List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val).getD p.2 0)
          (W - 1)) (fun _ ↦ Assembly.lifts_chain readHashes (readHashesId H)
            (lifts_readHashesId H) _ _ _ _ _ _ _ _) _) ?_
        rw [mapM_id, List.map_ofFn]
        congr 1
        funext i
        have hd := (TargetSum.outputEncoding u i).isLt
        show Gen.chain (readHashesId H) (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val
          i.val (encDigest (values i))
          ((List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val).getD i.val 0)
          (W - 1) = _
        rw [getD_ofFn (fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val) i, hw]
        exact chain_stop (hashesAgree_readHashesId H) P lay tree leaf i (values i) _ _
          (by omega) le_rfl
      rw [hE, hS, flatten_digests, map_eq_bind_pure_comp]
      have := reads_th (H := H) P (.leaf lay tree leaf)
        ((List.ofFn fun i ↦ @Concrete.recoverChain _ Id _ (Rpm.idHash (readFn H)) P lay tree leaf i
          (TargetSum.outputEncoding u i) (values i)).flatMap (bytesLE hashBytes))
      rw [← adrs_leaf] at this
      exact reads_bind this (reads_pure _ _)
  · rw [ite_eq_left (fun h ↦ hv ((digits_sum u).mp h)), TargetSum.decodeOutput, ite_eq_right hv]
    exact reads_pure _ _

end Steps

/-! ### Trees -/

section Trees

variable {H : Digests}

omit [Params] in
/-- `climb` on one more sibling, in any lawful monad. -/
theorem climb_succ {F : Type → Type} [Monad F] [LawfulMonad F] (node : ℕ → ℕ → Bytes → F Bytes)
    (value : Bytes) (index : ℕ) (g : ℕ → Bytes) (n : ℕ) :
    Gen.climb node value index ((List.range (n + 1)).map g) =
      Gen.climb node value index ((List.range n).map g) >>= fun below ↦
        node (n + 1) (index / 2 ^ (n + 1))
          (if index / 2 ^ n % 2 = 0 then below ++ g n else g n ++ below) := by
  simp only [Gen.climb, List.range_succ, List.map_append, List.zipIdx_append, List.foldlM_append,
    List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons,
    List.foldlM_nil, List.length_map, List.length_range, Nat.zero_add, bind_pure]

/-- **A path in a tree of a layer** reads as the typed `treeFold`. -/
theorem reads_treeFold (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : ℕ → Digest) (value : Digest) : ∀ n : ℕ,
    Reads H (Concrete.treeFold P lay tree leaf path n value : OracleComp HashSpec Digest)
      (Gen.climb (Gen.treeNode readHashes (bytesLE hashBytes P) (layerAddress lay) tree.val)
        (encDigest value) leaf.val ((List.range n).map fun z ↦ encDigest (path z)))
  | 0 => by
    simp only [List.range_zero, List.map_nil, Gen.climb, List.zipIdx_nil, List.foldlM_nil,
      Concrete.treeFold]
    exact reads_pure _ _
  | n + 1 => by
    rw [climb_succ, Concrete.treeFold]
    refine reads_bind (reads_treeFold P lay tree leaf path value n) ?_
    have hv : simulateQ (answer H) (Gen.climb (Gen.treeNode readHashes (bytesLE hashBytes P)
        (layerAddress lay) tree.val) (encDigest value) leaf.val
          ((List.range n).map fun z ↦ encDigest (path z))) =
        encDigest (evalWithAnswerFn (readFn H)
          (Concrete.treeFold P lay tree leaf path n value : OracleComp HashSpec Digest)) :=
      Eq.trans (Assembly.lifts_climb readHashes (readHashesId H) (lifts_readHashesId H)
          (node' := Gen.treeNode (readHashesId H) (bytesLE hashBytes P) (layerAddress lay) tree.val)
          (fun _ _ _ ↦ Assembly.lifts_th readHashes (readHashesId H) (lifts_readHashesId H) _ _ _)
          _ _ _)
        ((climb_treeFold (hashesAgree_readHashesId H) P lay tree leaf path value n).trans
          (congrArg _ ((@Natural.SchemeHom.map_treeFold _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) P lay tree leaf path n value).symm))
    dsimp only
    rw [hv, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hbit : leaf.val / 2 ^ n % 2 = 0
    · rw [ite_eq_left hbit, ite_eq_right (by simp [hbit])]
      have := reads_th (H := H) P (.node lay tree (n + 1) (leaf.val / 2 ^ (n + 1)))
        (Concrete.nodePayload (evalWithAnswerFn (readFn H)
          (Concrete.treeFold P lay tree leaf path n value : OracleComp HashSpec Digest)) (path n))
      rw [← adrs_node] at this
      exact this
    · have h1 : leaf.val / 2 ^ n % 2 = 1 := by omega
      rw [ite_eq_right hbit, ite_eq_left (by simp [h1])]
      have := reads_th (H := H) P (.node lay tree (n + 1) (leaf.val / 2 ^ (n + 1)))
        (Concrete.nodePayload (path n) (evalWithAnswerFn (readFn H)
          (Concrete.treeFold P lay tree leaf path n value : OracleComp HashSpec Digest)))
      rw [← adrs_node] at this
      exact this

/-- **A FORS path** reads as the typed `forsFold`. -/
theorem reads_forsFold (hs : Shape) (P : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (path : Fin forsHeight → Digest) (value : Digest) : ∀ n : ℕ, n ≤ forsHeight →
    Reads H (Concrete.forsFold P index κ leaf path n value : OracleComp HashSpec Digest)
      (Gen.climb (Gen.forsNode readHashes (bytesLE hashBytes P) (instanceTree index).val
          (instanceKeypair index).val κ.val) (encDigest value) leaf.val
        ((List.range n).map fun z ↦ encDigest (if h : z < forsHeight then path ⟨z, h⟩ else 0)))
  | 0, _ => by
    simp only [List.range_zero, List.map_nil, Gen.climb, List.zipIdx_nil, List.foldlM_nil,
      Concrete.forsFold]
    exact reads_pure _ _
  | n + 1, hn => by
    have hlevel : n < forsHeight := hn
    rw [climb_succ, Concrete.forsFold]
    refine reads_bind (reads_forsFold hs P index κ leaf path value n (by omega)) ?_
    have hv : simulateQ (answer H) (Gen.climb (Gen.forsNode readHashes (bytesLE hashBytes P)
        (instanceTree index).val (instanceKeypair index).val κ.val) (encDigest value) leaf.val
          ((List.range n).map fun z ↦
            encDigest (if h : z < forsHeight then path ⟨z, h⟩ else 0))) =
        encDigest (evalWithAnswerFn (readFn H)
          (Concrete.forsFold P index κ leaf path n value : OracleComp HashSpec Digest)) :=
      Eq.trans (Assembly.lifts_climb readHashes (readHashesId H) (lifts_readHashesId H)
          (node' := Gen.forsNode (readHashesId H) (bytesLE hashBytes P) (instanceTree index).val
            (instanceKeypair index).val κ.val)
          (fun _ _ _ ↦ Assembly.lifts_th readHashes (readHashesId H) (lifts_readHashesId H) _ _ _)
          _ _ _)
        ((climb_forsFold (hashesAgree_readHashesId H) hs P index κ leaf path value n
          (by omega)).trans
          (congrArg _ ((@Natural.SchemeHom.map_forsFold _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) P index κ leaf path n value).symm))
    dsimp only
    rw [hv, dite_eq_left hlevel, dite_eq_left hlevel, Nat.testBit_eq_decide_div_mod_eq]
    have hadrs := adrs_forsNode index κ ⟨n, hlevel⟩
      ⟨leaf.val / 2 ^ (n + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
    rw [show forsHeight - (n + 1) = A - (n + 1) by rw [hs.forsHeight_eq]] at hadrs
    by_cases hbit : leaf.val / 2 ^ n % 2 = 0
    · rw [ite_eq_left hbit, ite_eq_right (by simp [hbit])]
      have := reads_th (H := H) P (.forsNode index κ ⟨n, hlevel⟩
          ⟨leaf.val / 2 ^ (n + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩)
        (Concrete.nodePayload (evalWithAnswerFn (readFn H)
          (Concrete.forsFold P index κ leaf path n value : OracleComp HashSpec Digest))
          (path ⟨n, hlevel⟩))
      rw [← hadrs] at this
      exact this
    · have h1 : leaf.val / 2 ^ n % 2 = 1 := by omega
      rw [ite_eq_right hbit, ite_eq_left (by simp [h1])]
      have := reads_th (H := H) P (.forsNode index κ ⟨n, hlevel⟩
          ⟨leaf.val / 2 ^ (n + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩)
        (Concrete.nodePayload (path ⟨n, hlevel⟩) (evalWithAnswerFn (readFn H)
          (Concrete.forsFold P index κ leaf path n value : OracleComp HashSpec Digest)))
      rw [← hadrs] at this
      exact this

/-- **One FORS opening** reads as the typed `treeRecover`. -/
theorem reads_treeRecover (hs : Shape) (P : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (opening : TreeOpening) :
    Reads H (Concrete.treeRecover P index κ leaf opening : OracleComp HashSpec Digest)
      (Gen.forsNode readHashes (bytesLE hashBytes P) (instanceTree index).val
          (instanceKeypair index).val κ.val 0 leaf.val ((serializeTree opening).take N) >>=
        fun leafHash ↦ Gen.climb (Gen.forsNode readHashes (bytesLE hashBytes P)
          (instanceTree index).val (instanceKeypair index).val κ.val) leafHash leaf.val
          (chunks ((serializeTree opening).drop N) N)) := by
  have hlen : (bytesLE hashBytes opening.secret).length = N :=
    (bytesLE_length _ _).trans hashBytes_eq
  have hadrs := adrs_forsLeaf index κ leaf
  rw [show forsHeight - 0 = A - 0 by rw [hs.forsHeight_eq]] at hadrs
  have hpath : (List.ofFn fun i ↦ encDigest (opening.path i)) =
      (List.range forsHeight).map fun z ↦
        encDigest (if h : z < forsHeight then opening.path ⟨z, h⟩ else 0) := by
    rw [← ofFn_eq_map_range]
    congr 1
    funext i
    rw [dite_eq_left i.isLt]
  rw [serializeTree, List.take_left' hlen, List.drop_left' hlen, chunks_digests, hpath]
  unfold Concrete.treeRecover
  have hleaf := reads_th (H := H) P (.forsLeaf index κ leaf) (bytesLE hashBytes opening.secret)
  rw [← hadrs] at hleaf
  refine reads_bind hleaf ?_
  have hv : simulateQ (answer H) (Gen.forsNode readHashes (bytesLE hashBytes P)
      (instanceTree index).val (instanceKeypair index).val κ.val 0 leaf.val
        (bytesLE hashBytes opening.secret)) =
      encDigest (evalWithAnswerFn (readFn H)
        (Concrete.forsLeafHash P index κ leaf opening.secret : OracleComp HashSpec Digest)) :=
    Eq.trans (Assembly.lifts_th readHashes (readHashesId H) (lifts_readHashesId H) _ _ _)
      (((congrArg (fun a ↦ Gen.th (readHashesId H) _ a _) hadrs).trans
        (th_bridge (hashesAgree_readHashesId H) P _ _)).trans
        (congrArg _ ((@Natural.SchemeHom.map_forsLeafHash _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) P index κ leaf opening.secret).symm))
  rw [hv]
  exact reads_forsFold hs P index κ leaf opening.path _ forsHeight le_rfl

/-- **The FORS key from a signature** reads as the typed `forsRecover`. -/
theorem reads_forsRecover (hs : Shape) (P : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (openings : FTree → TreeOpening) :
    Reads H (Concrete.forsRecover P index leaves openings : OracleComp HashSpec ForsKey)
      (Gen.forsPkFromSig readHashes (bytesLE hashBytes P) (instanceTree index).val
        (instanceKeypair index).val (List.ofFn fun κ ↦ (leaves κ).val)
        (List.ofFn fun κ ↦ serializeTree (openings κ)).flatten) := by
  have hsize : ∀ κ, (serializeTree (openings κ)).length = (A + 1) * N := fun κ ↦ by
    rw [serializeTree_length, hs.forsHeight_eq, hashBytes_eq]
    rfl
  unfold Gen.forsPkFromSig Concrete.forsRecover
  rw [chunks_flatMap_ofFn (by decide) _ hsize, zip_ofFn, zipIdx_ofFn]
  refine reads_bind (reads_sequenceFin _ _ _ _ fun κ ↦ ?_) ?_
  · exact reads_treeRecover hs P index κ (leaves κ) (openings κ)
  · have hE : evalWithAnswerFn (readFn H) (Concrete.sequenceFin fun κ : FTree ↦
        (Concrete.treeRecover P index κ (leaves κ) (openings κ) : OracleComp HashSpec Digest)) =
        fun κ ↦ @Concrete.treeRecover _ Id _ (Rpm.idHash (readFn H)) P index κ (leaves κ)
          (openings κ) := by
      rw [eval_eq_map]
      rw [(@Natural.SchemeHom.map_sequenceFin _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)), sequenceFin_id]
      funext κ
      exact (@Natural.SchemeHom.map_treeRecover _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) _ _ _ _ _
    have hS : simulateQ (answer H) ((List.ofFn fun κ : FTree ↦
        (((leaves κ).val, serializeTree (openings κ)), κ.val)).mapM
          fun p : (ℕ × Bytes) × ℕ ↦ do
            let leafHash ← Gen.forsNode readHashes (bytesLE hashBytes P) (instanceTree index).val
              (instanceKeypair index).val p.2 0 p.1.1 (p.1.2.take N)
            Gen.climb (Gen.forsNode readHashes (bytesLE hashBytes P) (instanceTree index).val
              (instanceKeypair index).val p.2) leafHash p.1.1 (chunks (p.1.2.drop N) N)) =
        List.ofFn fun κ : FTree ↦ encDigest (@Concrete.treeRecover _ Id _
          (Rpm.idHash (readFn H)) P index κ (leaves κ) (openings κ)) := by
      refine Eq.trans (Lifts.mapM (g := fun p : (ℕ × Bytes) × ℕ ↦ do
          let leafHash ← Gen.forsNode (readHashesId H) (bytesLE hashBytes P)
            (instanceTree index).val (instanceKeypair index).val p.2 0 p.1.1 (p.1.2.take N)
          Gen.climb (Gen.forsNode (readHashesId H) (bytesLE hashBytes P) (instanceTree index).val
            (instanceKeypair index).val p.2) leafHash p.1.1 (chunks (p.1.2.drop N) N))
        (fun _ ↦ (Assembly.lifts_th readHashes (readHashesId H) (lifts_readHashesId H) _ _ _).bind
          fun _ ↦ Assembly.lifts_climb readHashes (readHashesId H) (lifts_readHashesId H)
            (fun _ _ _ ↦ Assembly.lifts_th readHashes (readHashesId H) (lifts_readHashesId H)
              _ _ _) _ _ _) _) ?_
      rw [mapM_id, List.map_ofFn]
      congr 1
      funext κ
      exact treeRecover_bridge (hashesAgree_readHashesId H) hs P index κ (leaves κ) (openings κ)
    dsimp only
    rw [hE, hS, flatten_digests]
    have := reads_th (H := H) P (.forsRoots index)
      ((List.ofFn fun κ ↦ @Concrete.treeRecover _ Id _ (Rpm.idHash (readFn H)) P index κ
        (leaves κ) (openings κ)).flatMap (bytesLE hashBytes))
    rw [← adrs_forsRoots] at this
    exact this

end Trees

/-! ### The digest and the layers -/

section Verify

variable {H : Digests}

theorem queriedInputs_sequenceFin_one {α : Type} (f : QueryImpl HashSpec Id) {n : ℕ}
    (hn : n = 0 + 1) (X : OracleComp HashSpec α) :
    queriedInputs f (Concrete.sequenceFin fun _ : Fin n ↦ X) = queriedInputs f X := by
  subst hn
  rw [Concrete.sequenceFin, queriedInputs_bind, queriedInputs_bind]
  simp [Concrete.sequenceFin]

/-- **The message digest** reads as the typed `messageDigest`: one call. -/
theorem reads_messageDigest (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) :
    Reads H (Concrete.messageDigest P root m R : OracleComp HashSpec MessageDigest)
      (Gen.digest readHashes (bytesBE hashBytes R) (bytesLE hashBytes P) (bytesLE hashBytes root)
        (bytesLE 40 m)) := by
  have hinput : bytesBE hashBytes R ++ bytesLE hashBytes P ++ bytesLE hashBytes root ++ FRAME ++
      bytesLE 40 m = messageDigestInput P root m R := by
    rw [messageDigestInput, framedMessage, FRAME, context_eq]
    simp only [List.append_assoc]
  unfold Reads Concrete.messageDigest Gen.digest
  rw [queriedInputs_bind, queriedInputs_sequenceFin_one _ digestCalls_eq_one, queriedInputs_pure,
    List.append_nil]
  simp only [Concrete.messageDigestCall, Concrete.oracleHash, HasQuery.query]
  rw [← bind_pure (liftM _), queriedInputs_query_bind, queriedInputs_pure]
  simp only [readHashes, logRun_bind, logRun_map, logRun_query, logRun_pure, List.append_nil,
    List.map_cons, List.map_nil, hinput]

/-- One layer of the typed verifier: the WOTS+C key that the layer's signature recovers from `M`,
then the root of its tree. -/
def layerRun (P : PublicParameter) (index : Index) (σ : Signature) (lay : Layer)
    (M : HashInput) : OracleComp HashSpec (Option Digest) := do
  let some value ← Concrete.otsLeaf P lay (Concrete.treeIndexAt index lay)
      (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues
    | return none
  some <$> Concrete.treeFold P lay (Concrete.treeIndexAt index lay)
    (Concrete.leafIndexAt index lay) (Concrete.signaturePath σ lay) (layerHeight lay) value

/-- The typed walk up the layers, one layer unfolded. -/
theorem verifyLayers_succ (P : PublicParameter) (index : Index) (σ : Signature) (r : ℕ)
    (hr : r < numLayers) (M : HashInput) :
    (Concrete.verifyLayers P index σ (r + 1) M : OracleComp HashSpec (Option Digest)) =
      layerRun P index σ ⟨r, hr⟩ M >>= fun o ↦ match o with
        | none => pure none
        | some root => if r = 0 then pure (some root)
            else Concrete.verifyLayers P index σ r (Concrete.rootPayload root) := by
  rw [Concrete.verifyLayers, dite_eq_left hr]
  simp only [layerRun, bind_assoc]
  congr 1
  funext o
  cases o with
  | none => simp
  | some v => simp [map_eq_bind_pure_comp, bind_assoc]

theorem eval_layerRun (P : PublicParameter) (index : Index) (σ : Signature) (lay : Layer)
    (M : HashInput) :
    evalWithAnswerFn (readFn H) (layerRun P index σ lay M) = layerRoot (readFn H) P index σ lay M := by
  have hO : evalWithAnswerFn (readFn H) (Concrete.otsLeaf P lay (Concrete.treeIndexAt index lay)
      (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues :
        OracleComp HashSpec (Option Digest)) =
      @Concrete.otsLeaf _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
        (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues := by
    rw [eval_eq_map]
    exact @Natural.SchemeHom.map_otsLeaf _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩)
      (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H) _ _ _ _ _ _ _
  unfold layerRun layerRoot
  rw [evalWithAnswerFn_bind, hO]
  cases @Concrete.otsLeaf _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
    (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues with
  | none => rfl
  | some v =>
    have hT : evalWithAnswerFn (readFn H) (Concrete.treeFold P lay (Concrete.treeIndexAt index lay)
        (Concrete.leafIndexAt index lay) (Concrete.signaturePath σ lay) (layerHeight lay) v :
          OracleComp HashSpec Digest) =
        @Concrete.treeFold _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
          (Concrete.leafIndexAt index lay) (Concrete.signaturePath σ lay) (layerHeight lay) v := by
      rw [eval_eq_map]
      exact @Natural.SchemeHom.map_treeFold _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩)
        (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H) _ _ _ _ _ _ _
    show evalWithAnswerFn (readFn H) (some <$> _) = _
    rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, hT]
    rfl

/-- **One layer** of the byte verifier reads as the typed layer. -/
theorem reads_layer (hs : Shape) (P : PublicParameter) (index : Index) (σ : Signature)
    (lay : Layer) (M : Bytes) :
    Reads H (layerRun P index σ lay M)
      (Gen.verifyLayer readHashes (bytesLE hashBytes P) index.val (layerAddress lay) M
        (serializeLayer (σ.layers lay))) := by
  have hlen : (bytesBE 4 (σ.layers lay).counter ++
      (List.ofFn (σ.layers lay).chainValues).flatMap (bytesLE hashBytes)).length = 4 + V * N := by
    rw [List.length_append, bytesBE_length 4 (σ.layers lay).counter, digest_vector_length, numChains_eq, hashBytes_eq]
    rfl
  have hpath : (List.ofFn fun i ↦ encDigest ((σ.layers lay).path i)) =
      (List.range (layerHeight lay)).map fun z ↦ encDigest (Concrete.signaturePath σ lay z) := by
    rw [← ofFn_eq_map_range]
    congr 1
    funext i
    rw [Concrete.signaturePath, dite_eq_left i.isLt]
  unfold Gen.verifyLayer layerRun
  rw [position_bridge hs index lay]
  dsimp only
  rw [serializeLayer, List.take_left' hlen, List.drop_left' hlen, chunks_digests, hpath]
  refine reads_bind (reads_otsLeaf P lay _ _ M _ _) ?_
  have hE : evalWithAnswerFn (readFn H) (Concrete.otsLeaf P lay (Concrete.treeIndexAt index lay)
      (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues :
        OracleComp HashSpec (Option Digest)) =
      @Concrete.otsLeaf _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
        (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues :=
    (@Natural.SchemeHom.map_otsLeaf _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) _ _ _ _ _ _ _
  have hS : simulateQ (answer H) (Gen.wotsPkFromSig readHashes (bytesLE hashBytes P)
      (layerAddress lay) (Concrete.treeIndexAt index lay).val (Concrete.leafIndexAt index lay).val M
      (bytesBE 4 (σ.layers lay).counter ++
        (List.ofFn (σ.layers lay).chainValues).flatMap (bytesLE hashBytes))) =
      (@Concrete.otsLeaf _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
        (Concrete.leafIndexAt index lay) M (σ.layers lay).counter
          (σ.layers lay).chainValues).map encDigest :=
    Eq.trans (Assembly.lifts_wotsPkFromSig readHashes (readHashesId H) (lifts_readHashesId H)
        _ _ _ _ _ _)
      (wotsPkFromSig_bridge (hashesAgree_readHashesId H) P lay _ _ M _ _)
  rw [hE, hS]
  cases @Concrete.otsLeaf _ Id _ (Rpm.idHash (readFn H)) P lay (Concrete.treeIndexAt index lay)
    (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues with
  | none => exact reads_pure _ _
  | some v => exact reads_map (reads_treeFold P lay _ _ _ v _) _ _

/-- One layer, then any two continuations reading alike at the related results. -/
theorem reads_layer_bind {β γ : Type} (hs : Shape) (P : PublicParameter) (index : Index)
    (σ : Signature) (lay : Layer) (M : Bytes) {k : ℕ} (hk : layerAddress lay = k)
    {Kt : Option Digest → OracleComp HashSpec β} {Kb : Option Bytes → OracleComp RSpec γ}
    (hK : ∀ o, Reads H (Kt o) (Kb (o.map encDigest))) :
    Reads H (layerRun P index σ lay M >>= Kt)
      (Gen.verifyLayer readHashes (bytesLE hashBytes P) index.val k M
        (serializeLayer (σ.layers lay)) >>= Kb) := by
  subst hk
  refine reads_bind (reads_layer hs P index σ lay M) ?_
  rw [eval_layerRun, Eq.trans (Assembly.lifts_verifyLayer readHashes (readHashesId H)
    (lifts_readHashesId H) _ _ _ _ _)
    (verifyLayer_bridge (hashesAgree_readHashesId H) hs P index σ lay M)]
  exact hK _

/-- **The byte verifier reads exactly the typed verifier's trace.** For parameters of the
specification's shape, run with the answers `H`, the byte verifier on the encodings of a public
key, a message and a signature reads the addresses of the inputs that the typed verifier queries
under `readFn H`, call for call. -/
theorem reads_verify (hs : Shape) (pk : PublicKey) (m : Message) (σ : Signature) :
    Reads H (Concrete.verify pk m σ : OracleComp HashSpec Bool)
      (Gen.verify readHashes (encPublicKey pk) (encMessage m) (encSignature σ)) := by
  have hn := hashBytes_eq
  have hsizes : ¬((encPublicKey pk).length ≠ 2 * N ∨ (encMessage m).length ≠ MSG_LEN ∨
      (encSignature σ).length ≠ SIG) := by
    simp only [encPublicKey, encMessage, encSignature, List.length_append,
      bytesLE_length hashBytes pk.parameter, bytesLE_length hashBytes pk.root, bytesLE_length 40 m,
      signature_size, hashBytes_eq, numChains_eq, hs.numLayers_eq, hs.totalHeight_eq,
      hs.forsTrees_eq, hs.forsHeight_eq]
    decide
  have hP : (encPublicKey pk).take N = bytesLE hashBytes pk.parameter :=
    List.take_left' ((bytesLE_length _ _).trans hn)
  have hroot : (encPublicKey pk).drop N = bytesLE hashBytes pk.root :=
    List.drop_left' ((bytesLE_length _ _).trans hn)
  have hlayers : (List.ofFn fun k : Fin numLayers ↦
      serializeLayer (σ.layers (layerUp k.val))).flatten =
      serializeLayer (σ.layers (layerUp 0)) ++
        (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))) := by
    rw [ofFn_eq_map_range fun k ↦ serializeLayer (σ.layers (layerUp k)), hs.numLayers_eq]
    simp [List.range_succ]
  have hR : (bytesBE hashBytes σ.randomness).length = N := (bytesBE_length _ _).trans hn
  have hF : ((List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten).length =
      K * (A + 1) * N := by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, serializeTree_length,
      List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hn,
      hs.forsTrees_eq, hs.forsHeight_eq]
    rfl
  have hL : ∀ k, k < 2 → (serializeLayer (σ.layers (layerUp k))).length = 4 + V * N + 5 * N := by
    intro k hk
    have h3 := hs.numLayers_eq
    have hh : layerHeight (layerUp k) = 5 := by
      simp only [layerHeight, layerUp, hs.lowerHeight_eq]
      rw [ite_eq_right (by omega)]
    rw [serializeLayer_length, hh, hn, numChains_eq]
    rfl
  have hsig : encSignature σ = bytesBE hashBytes σ.randomness ++
      ((List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten ++
        (serializeLayer (σ.layers (layerUp 0)) ++
          (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))))) := by
    rw [encSignature, serializeSignature, hlayers, List.append_assoc]
  have h1 : (encSignature σ).take N = bytesBE hashBytes σ.randomness := by
    rw [hsig]
    exact List.take_left' hR
  have h2 : ((encSignature σ).drop N).take (K * (A + 1) * N) =
      (List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten := by
    rw [hsig, List.drop_left' hR]
    exact List.take_left' hF
  have h3 : (encSignature σ).drop (N + K * (A + 1) * N) = serializeLayer (σ.layers (layerUp 0)) ++
      (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))) := by
    rw [hsig, ← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hR, hF])
  have e0 : (⟨2, by rw [hs.numLayers_eq]; omega⟩ : Layer) = layerUp 0 :=
    Fin.ext (by simp only [layerUp]; rw [hs.numLayers_eq])
  have e1 : (⟨1, by rw [hs.numLayers_eq]; omega⟩ : Layer) = layerUp 1 :=
    Fin.ext (by simp only [layerUp]; rw [hs.numLayers_eq])
  have e2 : (⟨0, by rw [hs.numLayers_eq]; omega⟩ : Layer) = layerUp 2 :=
    Fin.ext (by simp only [layerUp]; rw [hs.numLayers_eq])
  unfold Gen.verify
  rw [ite_eq_right hsizes]
  simp only [hP, hroot, h1, h2, h3, List.take_left' (hL 0 (by omega)),
    List.drop_left' (hL 0 (by omega)), List.take_left' (hL 1 (by omega)),
    List.drop_left' (hL 1 (by omega)), encMessage]
  unfold Concrete.verify
  refine reads_bind (reads_messageDigest pk.parameter pk.root m σ.randomness) ?_
  have hD := Eq.trans (Assembly.lifts_digest readHashes (readHashesId H) (lifts_readHashesId H)
      (bytesBE hashBytes σ.randomness) (bytesLE hashBytes pk.parameter)
      (bytesLE hashBytes pk.root) (bytesLE 40 m))
    (digest_bridge (hashesAgree_readHashesId H) hs pk.parameter pk.root m σ.randomness)
  have hE : evalWithAnswerFn (readFn H) (Concrete.messageDigest pk.parameter pk.root m
      σ.randomness : OracleComp HashSpec MessageDigest) =
      @Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H)) pk.parameter pk.root m
        σ.randomness :=
    (@Natural.SchemeHom.map_messageDigest _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) _ _ _ _
  dsimp only
  rw [hD, hE, position_zero hs]
  dsimp only
  refine reads_bind (reads_forsRecover hs pk.parameter _ _ σ.fors) ?_
  have hF' := Eq.trans (Assembly.lifts_forsPkFromSig readHashes (readHashesId H)
      (lifts_readHashesId H) _ _ _ _ _)
    (forsPkFromSig_bridge (hashesAgree_readHashesId H) hs pk.parameter
      (Concrete.digestIndex (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H)) pk.parameter
        pk.root m σ.randomness))
      (Concrete.digestLeaves (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H))
        pk.parameter pk.root m σ.randomness)) σ.fors)
  have hE' : evalWithAnswerFn (readFn H) (Concrete.forsRecover pk.parameter
      (Concrete.digestIndex (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H)) pk.parameter
        pk.root m σ.randomness))
      (Concrete.digestLeaves (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H))
        pk.parameter pk.root m σ.randomness)) σ.fors : OracleComp HashSpec ForsKey) =
      @Concrete.forsRecover _ Id _ (Rpm.idHash (readFn H)) pk.parameter
        (Concrete.digestIndex (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H))
          pk.parameter pk.root m σ.randomness))
        (Concrete.digestLeaves (@Concrete.messageDigest _ Id _ (Rpm.idHash (readFn H))
          pk.parameter pk.root m σ.randomness)) σ.fors :=
    (@Natural.SchemeHom.map_forsRecover _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ ↦ 0⟩) (Rpm.idHash (readFn H)) (Rpm.idShake fun _ ↦ 0) (evalHom H)) _ _ _ _
  rw [hF', hE']
  rw [congrArg (fun n ↦ (Concrete.verifyLayers pk.parameter _ σ n _ :
      OracleComp HashSpec (Option Digest))) hs.numLayers_eq,
    verifyLayers_succ _ _ _ 2 (by rw [hs.numLayers_eq]; omega), e0, bind_assoc]
  refine reads_layer_bind hs _ _ σ (layerUp 0) _
    (layerAddress_layerUp 0 (by rw [hs.numLayers_eq]; omega)) fun o0 ↦ ?_
  rcases o0 with _ | r0
  · simp only [Option.map_none, pure_bind]
    exact reads_pure _ _
  simp only [Option.map_some]
  rw [ite_eq_right (by decide), verifyLayers_succ _ _ _ 1 (by rw [hs.numLayers_eq]; omega), e1,
    bind_assoc]
  refine reads_layer_bind hs _ _ σ (layerUp 1) _
    (layerAddress_layerUp 1 (by rw [hs.numLayers_eq]; omega)) fun o1 ↦ ?_
  rcases o1 with _ | r1
  · simp only [Option.map_none, pure_bind]
    exact reads_pure _ _
  simp only [Option.map_some]
  rw [ite_eq_right (by decide), verifyLayers_succ _ _ _ 0 (by rw [hs.numLayers_eq]; omega), e2,
    bind_assoc]
  refine reads_layer_bind hs _ _ σ (layerUp 2) _
    (layerAddress_layerUp 2 (by rw [hs.numLayers_eq]; omega)) fun o2 ↦ ?_
  rcases o2 with _ | r2
  · simp only [Option.map_none, pure_bind]
    exact reads_pure _ _
  simp only [Option.map_some, ↓reduceIte, pure_bind]
  exact reads_pure _ _

end Verify

end leanSphincs.QuantumGame.Qrom.Assembly
