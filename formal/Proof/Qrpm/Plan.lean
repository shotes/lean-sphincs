module

public import Proof.Quantum.Games.Private
public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Games.Restriction
public import Proof.Quantum.Sponge.Typed
public import Proof.Transfer.Lanes

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private

variable {J S : Type}

def Good (u v : J → S) : Prop := Function.Injective u ∧ Function.Injective v

def Fits (u v : J → S) (π : Equiv.Perm S) : Prop := ∀ j, π (u j) = v j

def UniqueFit (u : (J → S) → J → S) : Prop :=
  ∀ v w π, Fits (u v) v π → Fits (u w) w π → v = w

abbrev Rate := Vector UInt8 136
abbrev Cap := Vector UInt8 64
abbrev Tail := Vector UInt8 180
abbrev Edge := Option (Slot × Fin 151)

def splitVec (m n : ℕ) : Vector UInt8 (m+n) ≃ Vector UInt8 m × Vector UInt8 n where
  toFun a := (vec (a.toList.take m) (by simp), vec (a.toList.drop m) (by simp))
  invFun p := p.1 ++ p.2
  left_inv a := Vector.toList_inj.mp (by simp)
  right_inv p := by
    apply Prod.ext <;> apply Vector.toList_inj.mp <;> simp only [vec_toList, Vector.toList_append]
    · exact List.take_left' Vector.length_toList
    · exact List.drop_left' Vector.length_toList

theorem splitVec_fst (m n : ℕ) (x : Vector UInt8 (m+n)) :
    ((splitVec m n x).1).toList = x.toList.take m := by simp [splitVec]

theorem splitVec_snd (m n : ℕ) (x : Vector UInt8 (m+n)) :
    ((splitVec m n x).2).toList = x.toList.drop m := by simp [splitVec]

def dropEmpty : Rate × Vector UInt8 0 ≃ Rate where
  toFun := Prod.fst
  invFun a := (a, Vector.replicate 0 0)
  left_inv _ := Prod.ext rfl (Vector.ext fun i hi ↦ False.elim (Nat.not_lt_zero i hi))
  right_inv _ := rfl

def rateEquiv : KeccakState ≃ Rate × Cap :=
  Lanes.stateEquiv.trans (dropEmpty.prodCongr (Equiv.refl Cap))

theorem rateEquiv_fst (x : KeccakState) : (rateEquiv x).1 = Keccak.rateBytes x :=
  (Lanes.rateBytes_eq x).symm

def takeWord (r : Rate) : Word := (splitVec 20 116 r).1

def regroup {A B C D E F : Type} (e : A ≃ B × C) (f : B ≃ D × E) (g : E × C ≃ F) :
    A ≃ D × F :=
  e.trans ((f.prodCongr (Equiv.refl C)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl D).prodCongr g)))

private theorem regroup_fst {A B C D E F : Type} (e : A ≃ B × C) (f : B ≃ D × E)
    (g : E × C ≃ F) (x : A) : (regroup e f g x).1 = (f (e x).1).1 := rfl

def headEquiv : KeccakState ≃ Word × Tail :=
  regroup rateEquiv (splitVec 20 116) (splitVec 116 64).symm

theorem headEquiv_fst (x : KeccakState) : (headEquiv x).1 = takeWord (Keccak.rateBytes x) := by
  rw [headEquiv, regroup_fst, rateEquiv_fst, takeWord]

def fillRate (r : Edge → Rate) (z : Edge → Cap) : Edge → KeccakState :=
  fun j ↦ rateEquiv.symm (r j,z j)

def fillHead (r : Bases) (z : Req → Tail) : Req → KeccakState :=
  fun m ↦ headEquiv.symm (r m,z m)

def firstShake (x : Bytes) := leanSphincs.Quantum.Layout.firstInput Keccak.shakePadFirst x

def firstPrf (P : Word) (k : Seed) (m : Req) := QuantumBridge.absorbOne (prfInput P k m)

def keyP (r : Rate) := takeWord r

def keyK (r : Rate) : Seed := (splitVec 32 84 (splitVec 20 116 r).2).1

def visibleP (v : Edge → KeccakState) := keyP (Keccak.rateBytes (v none))

def visibleK (v : Edge → KeccakState) := keyK (Keccak.rateBytes (v none))

theorem length_rates (rs : List Rate) : (rs.flatMap Vector.toList).length = rs.length * 136 := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- The 151 rates of one slot flattened by 136 bytes; the last 56 bytes are dropped. -/
def rateStream (r : Fin 151 → Rate) : Stream :=
  vec (((List.ofFn r).flatMap Vector.toList).take 20480)
    (by rw [List.length_take, length_rates, List.length_ofFn]; rfl)

def streams (r : Edge → Rate) : Table := fun i ↦ rateStream (fun j ↦ r (some (i,j)))

def visibleT (v : Edge → KeccakState) : Table := streams (Keccak.rateBytes ∘ v)

def visibleR (v : Req → KeccakState) : Bases := fun m ↦ takeWord (Keccak.rateBytes (v m))

/-- All first blocks are computed from the same seed; only the KEYS edge chooses P.
Subsequent edges deliberately start at the previous output. -/
def shakeSource (p : Profile) (s : Seed) (v : Edge → KeccakState) : Edge → KeccakState
  | none => firstShake (keyInput p s)
  | some (i, j) => if hj : j.val = 0 then firstShake (slotInput (visibleP v) s i)
    else v (some (i, ⟨j.val - 1, by omega⟩))

def prfSource (P : Word) (k : Seed) (_ : Req → KeccakState) : Req → KeccakState := firstPrf P k

end leanSphincs.QuantumGame.Qrpm
