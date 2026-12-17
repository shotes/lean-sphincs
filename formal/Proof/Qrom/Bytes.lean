module

public import Proof.Quantum.Games.Private
public import Proof.Quantum.Games.Average

@[expose] public section

/-! # The QROM answers as byte vectors

A response register of `8 n` coordinates is the vector of its `n` little-endian bytes
(`bytesEquiv`): the digest answers are 32 bytes, the expansion answers one `Stream`. The
expansion function on `Option Slot` decodes to the private material of `Private.middle`: the
`KEYS` cell (`none`) holds `P` and `k` in its first 52 bytes, every other cell is a full stream.
A digest function on requests decodes to `Bases` by its first 20 bytes. Uniform functions decode
to uniform and independent `P`, `k`, `T` (`avg_keys`) and `R` (`avg_bases`). -/

namespace leanSphincs.QuantumGame.Qrom

open Spec Private QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

/-! ### Splitting vectors -/

/-- A vector of `n = a + b` entries as its first `a` and its last `b` entries. -/
def split {α : Type} {a b n : ℕ} (h : a + b = n) : Vector α n ≃ Vector α a × Vector α b where
  toFun v := (Vector.ofFn fun i ↦ v[i.val]'(by have := i.isLt; omega),
    Vector.ofFn fun i ↦ v[a + i.val]'(by have := i.isLt; omega))
  invFun p := Vector.ofFn fun i ↦
    if hi : i.val < a then p.1[i.val] else p.2[i.val - a]'(by have := i.isLt; omega)
  left_inv v := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    split
    · rfl
    · congr 1
      omega
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i hi
      simp
    · ext i hi
      simp

theorem toList_split_symm {α : Type} {a b n : ℕ} (h : a + b = n) (p : Vector α a × Vector α b) :
    ((split h).symm p).toList = p.1.toList ++ p.2.toList := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  by_cases hi : i < a <;> simp [split, List.getElem_append, hi]

theorem toList_split {α : Type} {a b n : ℕ} (h : a + b = n) (v : Vector α n) :
    v.toList = (split h v).1.toList ++ (split h v).2.toList := by
  rw [← toList_split_symm h, Equiv.symm_apply_apply]

/-! ### Bytes of a response register -/

/-- The little-endian bytes of `8 n` response coordinates. -/
def toBytes (n : ℕ) (x : Bits (8 * n)) : Vector UInt8 n :=
  Vector.ofFn fun i ↦ UInt8.ofBitVec (((bitsEquiv (8 * n)).symm x).extractLsb' (8 * i.val) 8)

theorem toList_toBytes (n : ℕ) (x : Bits (8 * n)) :
    (toBytes n x).toList = bytesLE n ((bitsEquiv (8 * n)).symm x) := by
  simp only [toBytes, Vector.toList_ofFn, bytesLE]

theorem bytesLE_injective {n : ℕ} {x y : BitVec (8 * n)} (h : bytesLE n x = bytesLE n y) :
    x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbits : x.extractLsb' (8 * (i / 8)) 8 = y.extractLsb' (8 * (i / 8)) 8 := by
    simpa using congrArg UInt8.toBitVec (congrFun hfun ⟨i / 8, by omega⟩)
  have hlsb := congrArg (fun b : BitVec 8 ↦ b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem toBytes_injective (n : ℕ) : Function.Injective (toBytes n) := fun x y h ↦
  (bitsEquiv _).symm.injective
    (bytesLE_injective (by rw [← toList_toBytes, ← toList_toBytes, h]))

theorem card_byte : Fintype.card UInt8 = 2 ^ 8 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

theorem card_bytes (n : ℕ) : Fintype.card (Vector UInt8 n) = 2 ^ (8 * n) := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 n), Fintype.card_fun, Fintype.card_fin,
    card_byte, pow_mul]

noncomputable def bytesEquiv (n : ℕ) : Bits (8 * n) ≃ Vector UInt8 n :=
  Equiv.ofBijective (toBytes n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨toBytes_injective n, by rw [card_bits, card_bytes]⟩)

theorem toList_bytesEquiv (n : ℕ) (x : Bits (8 * n)) :
    (bytesEquiv n x).toList = bytesLE n ((bitsEquiv (8 * n)).symm x) :=
  toList_toBytes n x

noncomputable def digestEquiv : DigestResponse ≃ Vector UInt8 32 := bytesEquiv 32

noncomputable def streamEquiv : ExpansionResponse ≃ Stream := bytesEquiv 20480

theorem digestEquiv_toList (x : DigestResponse) :
    (digestEquiv x).toList = bytesLE 32 ((bitsEquiv 256).symm x) :=
  toList_bytesEquiv 32 x

theorem streamEquiv_toList (x : ExpansionResponse) :
    (streamEquiv x).toList = bytesLE 20480 ((bitsEquiv (8 * 20480)).symm x) :=
  toList_bytesEquiv 20480 x

/-! ### Decoding the private material -/

/-- The unread tail of the `KEYS` cell. -/
abbrev Rest := Vector UInt8 20428

/-- The `KEYS` cell as `P`, `k` and the unread rest. -/
noncomputable def keysEquiv : ExpansionResponse ≃ Word × Seed × Rest :=
  streamEquiv.trans ((split (show 20 + 20460 = 20480 from rfl)).trans
    (Equiv.prodCongr (Equiv.refl _) (split (show 32 + 20428 = 20460 from rfl))))

noncomputable def Pof (x : ExpansionResponse) : Word := (keysEquiv x).1

noncomputable def Kof (x : ExpansionResponse) : Seed := (keysEquiv x).2.1

noncomputable def Tof (v : Option Slot → ExpansionResponse) : Table :=
  fun i ↦ streamEquiv (v (some i))

noncomputable def Rof (w : Req → DigestResponse) : Bases :=
  fun m ↦ (split (show 20 + 12 = 32 from rfl) (digestEquiv (w m))).1

theorem keys_bytes (x : ExpansionResponse) :
    (bytesLE 20480 ((bitsEquiv (8 * 20480)).symm x)).take 52 =
      (Pof x).toList ++ (Kof x).toList := by
  rw [← streamEquiv_toList, toList_split (show 20 + 20460 = 20480 from rfl),
    toList_split (show 32 + 20428 = 20460 from rfl) (split _ _).2, ← List.append_assoc,
    List.take_left' (by simp)]
  rfl

theorem Tof_toList (v : Option Slot → ExpansionResponse) (i : Slot) :
    (Tof v i).toList = bytesLE 20480 ((bitsEquiv (8 * 20480)).symm (v (some i))) :=
  streamEquiv_toList _

theorem Rof_toList (w : Req → DigestResponse) (m : Req) :
    (Rof w m).toList = (bytesLE 32 ((bitsEquiv 256).symm (w m))).take 20 := by
  rw [← digestEquiv_toList, toList_split (show 20 + 12 = 32 from rfl),
    List.take_left' (by simp)]
  rfl

/-! ### Uniform decoding -/

theorem avg_keys (f : Word → Seed → Table → ℝ≥0∞) :
    avg (fun v : Option Slot → ExpansionResponse ↦ f (Pof (v none)) (Kof (v none)) (Tof v)) =
      avg fun P ↦ avg fun k ↦ avg fun T ↦ f P k T :=
  calc avg (fun v : Option Slot → ExpansionResponse ↦ f (Pof (v none)) (Kof (v none)) (Tof v))
      = avg (fun t : ExpansionResponse × (Slot → ExpansionResponse) ↦
          f (Pof t.1) (Kof t.1) fun i ↦ streamEquiv (t.2 i)) :=
        (avg_equiv (Equiv.piOptionEquivProd (β := fun _ ↦ ExpansionResponse)).symm _).symm
    _ = avg fun x ↦ avg fun s : Slot → ExpansionResponse ↦
          f (Pof x) (Kof x) fun i ↦ streamEquiv (s i) := avg_prod _
    _ = avg fun x ↦ avg (f (Pof x) (Kof x)) := avg_congr fun x ↦
        avg_equiv (Equiv.arrowCongr (Equiv.refl Slot) streamEquiv) (f (Pof x) (Kof x))
    _ = avg fun t : Word × Seed × Rest ↦ avg (f t.1 t.2.1) :=
        avg_equiv keysEquiv fun t ↦ avg (f t.1 t.2.1)
    _ = avg fun P ↦ avg fun k ↦ avg fun T ↦ f P k T := by
        rw [avg_prod]
        refine avg_congr fun P ↦ ?_
        rw [avg_prod]
        refine avg_congr fun k ↦ ?_
        have : Nonempty Rest := ⟨Vector.replicate 20428 0⟩
        exact avg_const (T := Rest) (avg fun T ↦ f P k T)

theorem avg_bases (f : Bases → ℝ≥0∞) :
    avg (fun w : Req → DigestResponse ↦ f (Rof w)) = avg f :=
  calc avg (fun w : Req → DigestResponse ↦ f (Rof w))
      = avg fun t : Bases × (Req → Vector UInt8 12) ↦ f t.1 :=
        avg_equiv ((Equiv.arrowCongr (Equiv.refl Req)
          (digestEquiv.trans (split (show 20 + 12 = 32 from rfl)))).trans
            (Equiv.arrowProdEquivProdArrow _ _ _)) fun t ↦ f t.1
    _ = avg f := by
        rw [avg_prod]
        refine avg_congr fun R ↦ ?_
        have : Nonempty (Req → Vector UInt8 12) := ⟨fun _ ↦ Vector.replicate 12 0⟩
        exact avg_const (T := Req → Vector UInt8 12) (f R)

end leanSphincs.QuantumGame.Qrom
