module

public import Proof.Spec.Decode
public import Proof.Scheme.Layout
public import Proof.Quantum.Compat.Game

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # The byte codec of keys, messages and signatures, decoded

The decoders of `Proof/Spec/Decode.lean` invert the encoders of `Proof/Spec/Codec.lean` on every
value of the proofs' types: `decSignature_encSignature`, `decPublicKey_encPublicKey` and
`decMessage_reqOf`. Every encoded signature has `SIG` bytes (`encSignature_length`). Together with
`encSignature_decSignature` a signature of the proofs is exactly a byte string of `SIG` bytes; the
other byte strings are not identified with any signature. -/

namespace leanSphincs.Quantum.Codec

open leanSphincs.Spec

/-! ### Chunks of a concatenation -/

/-- Chunk `i` of `n` concatenated lists of the sizes `size j`, followed by anything, is list `i`. -/
theorem chunkAt_flatten_ofFn_append {α : Type} (size : ℕ → ℕ) : ∀ {n : ℕ} (f : Fin n → List α)
    (B : List α), (∀ j, (f j).length = size j.val) → ∀ i : Fin n,
      chunkAt size ((List.ofFn f).flatten ++ B) i.val = f i
  | 0, _, _, _, i => i.elim0
  | n + 1, f, B, hf, i => by
    have hlen : ((List.ofFn fun j : Fin n ↦ f j.castSucc).flatten).length =
        ∑ j ∈ Finset.range n, size j := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ size j)]
      exact Finset.sum_congr rfl fun j _ ↦ hf j.castSucc
    rw [List.ofFn_succ_last, List.flatten_append, List.flatten_singleton, List.append_assoc]
    by_cases hi : i.val < n
    · have := chunkAt_flatten_ofFn_append size (fun j : Fin n ↦ f j.castSucc) (f (Fin.last n) ++ B)
        (fun j ↦ hf j.castSucc) ⟨i.val, hi⟩
      rw [this]
      exact congrArg f (Fin.ext rfl)
    · have hn : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hn
      simp only [chunkAt, Fin.val_last]
      rw [List.drop_left' hlen]
      exact List.take_left' (hf _)

/-! ### Signatures -/

variable [Params]

theorem ofBytesBE_bytesBE {n : ℕ} (v : BitVec (8 * n)) : ofBytesBE n (bytesBE n v) = v := by
  rw [ofBytesBE, bytesBE, List.reverse_reverse, ofBytesLE_bytesLE]

theorem decDigests_flatMap {n : ℕ} (g : Fin n → Digest) :
    decDigests n ((List.ofFn g).flatMap (bytesLE hashBytes)) = g := by
  funext i
  have h := chunkAt_flatten_ofFn_append (fun _ ↦ hashBytes) (fun j ↦ bytesLE hashBytes (g j)) []
    (fun j ↦ bytesLE_length _ _) i
  rw [List.append_nil] at h
  rw [decDigests, List.flatMap_def, List.map_ofFn]
  rw [show (bytesLE hashBytes ∘ g) = fun j ↦ bytesLE hashBytes (g j) from rfl, h]
  exact ofBytesLE_bytesLE (n := hashBytes) (g i)

theorem decTree_serializeTree (t : TreeOpening) : decTree (serializeTree t) = t := by
  rcases t with ⟨secret, path⟩
  simp only [decTree, serializeTree]
  rw [List.take_left' (bytesLE_length _ _), List.drop_left' (bytesLE_length _ _),
    ofBytesLE_bytesLE (n := hashBytes), decDigests_flatMap]

theorem decLayer_serializeLayer {lay : Layer} (part : LayerSignature lay) :
    decLayer lay (serializeLayer part) = part := by
  rcases part with ⟨counter, chainValues, path⟩
  have hc := bytesBE_length 4 counter
  have hv := digest_vector_length chainValues
  simp only [decLayer, serializeLayer]
  rw [List.append_assoc, List.take_left' hc, List.drop_left' hc, List.take_left' hv,
    ← List.append_assoc, List.drop_left' (by rw [List.length_append, hc, hv]),
    ofBytesBE_bytesBE, decDigests_flatMap, decDigests_flatMap]

theorem deserializeSignature_serializeSignature (σ : Signature) :
    deserializeSignature (serializeSignature σ) = σ := by
  rcases σ with ⟨randomness, fors, layers⟩
  have hr := bytesBE_length hashBytes randomness
  have hF : ((List.ofFn fun κ : FTree ↦ serializeTree (fors κ)).flatten).length =
      forsTrees * (hashBytes * (forsHeight + 1)) := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, serializeTree_length]
  simp only [deserializeSignature, serializeSignature]
  congr 1
  · rw [List.append_assoc, List.take_left' hr, ofBytesBE_bytesBE]
  · funext κ
    rw [List.append_assoc, List.drop_left' hr,
      chunkAt_flatten_ofFn_append _ _ _ (fun j ↦ serializeTree_length _) κ,
      decTree_serializeTree]
  · funext lay
    rw [List.drop_left' (by rw [List.length_append, hr, hF])]
    have hk : numLayers - 1 - lay.val < numLayers := by have := lay.isLt; omega
    have h := chunkAt_flatten_ofFn_append layerSize
      (fun k : Fin numLayers ↦ serializeLayer (layers (layerUp k.val))) []
      (fun k ↦ serializeLayer_length _) ⟨_, hk⟩
    rw [List.append_nil] at h
    rw [h]
    have hup : layerUp (numLayers - 1 - lay.val) = lay :=
      Fin.ext (by have := lay.isLt; show numLayers - 1 - (numLayers - 1 - lay.val) = lay.val; omega)
    generalize layerUp (numLayers - 1 - lay.val) = l at hup ⊢
    subst hup
    exact decLayer_serializeLayer _

/-! ### Public keys -/

/-- The proofs' public key of the bytes `P ‖ root`. -/
def decPublicKey (bytes : Bytes) : PublicKey where
  root := ofBytesLE hashBytes (bytes.drop hashBytes)
  parameter := ofBytesLE hashBytes (bytes.take hashBytes)

theorem decPublicKey_encPublicKey (pk : PublicKey) : decPublicKey (encPublicKey pk) = pk := by
  rcases pk with ⟨root, parameter⟩
  simp only [decPublicKey, encPublicKey]
  rw [List.take_left' (bytesLE_length _ _), List.drop_left' (bytesLE_length _ _),
    ofBytesLE_bytesLE (n := hashBytes), ofBytesLE_bytesLE (n := hashBytes)]

end leanSphincs.Quantum.Codec

namespace leanSphincs.Quantum.Codec

open leanSphincs.Spec QuantumGame

theorem decSignature_encSignature (p : Profile) (σ : @Signature p.params) :
    decSignature p (@encSignature p.params σ) = σ :=
  @deserializeSignature_serializeSignature p.params σ

theorem encSignature_injective (p : Profile) : Function.Injective (@encSignature p.params) :=
  fun a b h ↦ by rw [← decSignature_encSignature p a, h, decSignature_encSignature]

theorem encSignature_length (p : Profile) (σ : @Signature p.params) :
    (@encSignature p.params σ).length = SIG := by
  cases p
  exacts [(@signature_size (Profile.params .standard) σ).trans rfl,
    (@signature_size (Profile.params .automated) σ).trans rfl]

theorem SIG_pos : 0 < SIG := by decide

/-! ### Messages -/

/-- A message of the proofs as a signing request: its 40 bytes. -/
def reqOf (m : Message) : Req := ⟨(encMessage m).toArray, by simp [encMessage]; rfl⟩

theorem toList_reqOf (m : Message) : (reqOf m).toList = encMessage m := by
  simp [reqOf]

theorem decMessage_reqOf (m : Message) : decMessage (reqOf m) = m := by
  rw [decMessage, toList_reqOf]
  exact ofBytesLE_bytesLE (n := 40) m

theorem reqOf_decMessage (r : Req) : reqOf (decMessage r) = r :=
  Vector.toList_inj.mp ((toList_reqOf _).trans (encMessage_decMessage r))

theorem reqOf_injective : Function.Injective reqOf :=
  fun a b h ↦ by rw [← decMessage_reqOf a, h, decMessage_reqOf]

/-- Signing requests are the messages of the proofs. -/
def messageEquiv : Req ≃ Message where
  toFun := decMessage
  invFun := reqOf
  left_inv := reqOf_decMessage
  right_inv := decMessage_reqOf

end leanSphincs.Quantum.Codec

end
