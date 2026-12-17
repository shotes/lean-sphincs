module

public import Proof.Qrpm.Plan

@[expose] public section

/-! The uniform visible rate material splits into the key word, the key seed and the
expansion tables, each uniform and independent. Only generic equivalences are used. -/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private

section Generic

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Projecting a uniform value along the first factor of an equivalence is uniform. -/
theorem avg_fst [Nonempty C] (e : A ≃ B × C) (h : B → ℝ≥0∞) :
    avg (fun a ↦ h (e a).1) = avg h :=
  (avg_equiv e fun x ↦ h x.1).trans ((avg_prod _).trans (avg_congr fun b ↦ avg_const (h b)))

/-- Pointwise version of `avg_fst` for independent tables. -/
theorem avg_pi_fst [Fintype I] [DecidableEq I] [Nonempty C] (e : A ≃ B × C)
    (h : (I → B) → ℝ≥0∞) : avg (fun g : I → A ↦ h fun i ↦ (e (g i)).1) = avg h :=
  avg_fst (((Equiv.refl I).arrowCongr e).trans
    (Equiv.arrowProdEquivProdArrow I (fun _ ↦ B) fun _ ↦ C)) h

end Generic

theorem splitVec_symm_toList (m n : ℕ) (a : Vector UInt8 m) (b : Vector UInt8 n) :
    ((splitVec m n).symm (a,b)).toList = a.toList ++ b.toList :=
  Vector.toList_append

/-- Concatenate `m` byte blocks of length `n`. -/
def flatVec : (m n : ℕ) → (Fin m → Vector UInt8 n) ≃ Vector UInt8 (m * n)
  | 0, n =>
    { toFun _ := Vector.cast (Nat.zero_mul n).symm #v[]
      invFun _ := Fin.elim0
      left_inv _ := funext fun i ↦ i.elim0
      right_inv x := Vector.toList_inj.mp (by
        rw [List.eq_nil_of_length_eq_zero (by simp : x.toList.length = 0)]
        rfl) }
  | m+1, n =>
    (Fin.consEquiv fun _ ↦ Vector UInt8 n).symm.trans
      (((Equiv.refl _).prodCongr (flatVec m n)).trans ((splitVec n (m * n)).symm.trans
        { toFun := Vector.cast ((Nat.succ_mul m n).trans (Nat.add_comm _ _)).symm
          invFun := Vector.cast ((Nat.succ_mul m n).trans (Nat.add_comm _ _))
          left_inv _ := Vector.toList_inj.mp rfl
          right_inv _ := Vector.toList_inj.mp rfl }))

theorem flatVec_toList : (m n : ℕ) → (r : Fin m → Vector UInt8 n) →
    (flatVec m n r).toList = (List.ofFn r).flatMap Vector.toList
  | 0, _, _ => by rw [List.ofFn_zero]; rfl
  | m+1, n, r => by
    change ((splitVec n (m * n)).symm (r 0, flatVec m n (Fin.tail r))).toList = _
    rw [splitVec_symm_toList, flatVec_toList m n, List.ofFn_succ, List.flatMap_cons]
    rfl

/-- The key rate block: `P`, `k` and the 84 unused bytes. -/
def keySplit : Rate ≃ Word × Seed × Vector UInt8 84 :=
  (splitVec 20 116).trans ((Equiv.refl Word).prodCongr (splitVec 32 84))

theorem keySplit_fst (r : Rate) : (keySplit r).1 = keyP r := rfl

theorem keySplit_snd_fst (r : Rate) : (keySplit r).2.1 = keyK r := rfl

/-- The 151 rate blocks of one slot: its stream and the 56 discarded bytes. -/
def streamSplit : (Fin 151 → Rate) ≃ Stream × Vector UInt8 56 :=
  (flatVec 151 136).trans (splitVec 20480 56)

theorem streamSplit_fst (r : Fin 151 → Rate) : (streamSplit r).1 = rateStream r :=
  Vector.toList_inj.mp <| (splitVec_fst 20480 56 (flatVec 151 136 r)).trans <| by
    rw [flatVec_toList, rateStream, vec_toList]

/-- Separate the key edge from the slot edges. -/
def edgeSplit : (Edge → Rate) ≃ Rate × (Slot → Fin 151 → Rate) :=
  (Equiv.piOptionEquivProd (β := fun _ ↦ Rate)).trans
    ((Equiv.refl Rate).prodCongr (Equiv.curry Slot (Fin 151) Rate))

theorem avg_material (f : Word → Seed → Table → ℝ≥0∞) :
    avg (fun r : Edge → Rate ↦ f (keyP (r none)) (keyK (r none)) (streams r)) =
      avg fun P ↦ avg fun k ↦ avg fun T ↦ f P k T := by
  have hT (P : Word) (k : Seed) :
      avg (fun y : Slot → Fin 151 → Rate ↦ f P k fun i ↦ rateStream (y i)) =
        avg fun T ↦ f P k T := by
    have h1 := avg_pi_fst (I := Slot) streamSplit (f P k)
    have h2 : avg (fun y : Slot → Fin 151 → Rate ↦ f P k fun i ↦ rateStream (y i)) =
        avg (fun y : Slot → Fin 151 → Rate ↦ f P k fun i ↦ (streamSplit (y i)).1) :=
      avg_congr fun y ↦ congrArg (f P k) (funext fun i ↦ (streamSplit_fst (y i)).symm)
    rw [h2]
    exact h1
  calc _ = avg (fun x : Rate × (Slot → Fin 151 → Rate) ↦
          f (keyP x.1) (keyK x.1) fun i ↦ rateStream (x.2 i)) :=
        avg_equiv edgeSplit fun x ↦ f (keyP x.1) (keyK x.1) fun i ↦ rateStream (x.2 i)
    _ = avg fun a : Rate ↦ avg fun T ↦ f (keyP a) (keyK a) T :=
        (avg_prod _).trans (avg_congr fun a ↦ hT (keyP a) (keyK a))
    _ = avg fun x : Word × Seed × Vector UInt8 84 ↦ avg fun T ↦ f x.1 x.2.1 T :=
        avg_equiv keySplit fun x ↦ avg fun T ↦ f x.1 x.2.1 T
    _ = _ := (avg_prod _).trans (avg_congr fun P ↦ (avg_prod _).trans
        (avg_congr fun k ↦ avg_const (T := Vector UInt8 84) (avg fun T ↦ f P k T)))

end leanSphincs.QuantumGame.Qrpm
