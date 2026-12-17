module

public import Proof.Quantum.Games.Public
public import Proof.Spec.CountBlocks

@[expose] public section

/-! Intermediate games use the same signing and verification code as the public games. The
expansion material is indexed by the whole compressed address, not by a signature number.
The only message-dependent private table is indexed by the exact 40-byte request. -/

namespace leanSphincs.QuantumGame.Private

open Spec

abbrev Word := Vector UInt8 20
abbrev Stream := Vector UInt8 20480
abbrev Slot := {a : Vector UInt8 22 // a.toList ≠ adrs 0 0 KEYS}
abbrev Table := Slot → Stream
abbrev Bases := Req → Word
abbrev Hash := Bytes → Bytes

def keyInput (p : Profile) (s : Seed) : Bytes :=
  TAG ++ List.replicate 8 0 ++ be 1 p.b ++ adrs 0 0 KEYS ++ s.toList

def slotInput (P : Word) (s : Seed) (i : Slot) : Bytes :=
  P.toList ++ i.val.toList ++ s.toList

def prfInput (P : Word) (k : Seed) (m : Req) : Bytes :=
  k.toList ++ P.toList ++ FRAME ++ m.toList

def zeros : Seed := Vector.replicate 32 0

/-- Extend finite streams to a sized hash. Only the prefix case is used by `Spec.Gen`. -/
def resize (x : Bytes) (n : ℕ) : Bytes := x.take n ++ List.replicate (n - x.length) 0

theorem resize_eq {x : Bytes} {n : ℕ} (h : n ≤ x.length) : resize x n = x.take n := by
  simp [resize, Nat.sub_eq_zero_of_le h]

theorem length_resize (x : Bytes) (n : ℕ) : (resize x n).length = n := by
  simp only [resize, List.length_append, List.length_take, List.length_replicate]
  omega

def vec {n : ℕ} (a : Bytes) (ha : a.length = n) : Vector UInt8 n :=
  ⟨a.toArray, by simp [ha]⟩

@[simp] theorem vec_toList {n : ℕ} (a : Bytes) (h : a.length = n) : (vec a h).toList = a := by
  simp [vec]

def readSlot (P : Word) (k : Seed) (T : Table) (a : Bytes) : Bytes :=
  if ha : a.length = 22 then
    if hk : a ≠ adrs 0 0 KEYS then
      (T ⟨vec a ha, by simpa using hk⟩).toList
    else P.toList ++ k.toList
  else []

def expansion (P : Word) (k : Seed) (T : Table) (x : Bytes) (n : ℕ) : Bytes :=
  resize (readSlot P k T ((x.drop 20).take 22)) n

def hashes (H : Hash) (P : Word) (k : Seed) (T : Table) : Hashes Id :=
  ⟨H, expansion P k T⟩

/-- The SHAKE-independent game still uses `k` privately to compute the PRF. -/
def middle (p : Profile) (H : Hash) (P : Word) (k : Seed) (T : Table) : Honest :=
  honest p zeros (hashes H P k T)

/-- On valid honest traces the only 112-byte call is PRF_msg. Only its first 20 bytes are
read; the remaining 12 bytes here are not public oracle responses. -/
def withBases (H : Hash) (R : Bases) (x : Bytes) : Bytes :=
  if hx : x.length = 112 then
    (R (vec (x.drop 72) (by rw [List.length_drop, hx]; rfl))).toList ++
      List.replicate 12 0
  else H x

def detached (p : Profile) (H : Hash) (P : Word) (T : Table) (R : Bases) : Honest :=
  middle p (withBases H R) P zeros T

theorem sized (H : Hash) (hH : ∀ x, (H x).length = 32) (P : Word) (k : Seed) (T : Table) :
    (hashes H P k T).Sized := ⟨hH, fun _ _ ↦ length_resize ..⟩

theorem length_withBases {H : Hash} (hH : ∀ x, (H x).length = 32) (R : Bases) (x : Bytes) :
    (withBases H R x).length = 32 := by
  unfold withBases
  split
  · simp
  · exact hH x

theorem length_keyInput (p : Profile) (s : Seed) : (keyInput p s).length = 74 := by
  simp [keyInput, adrs_length, TAG_length, be]

theorem length_slotInput (P : Word) (s : Seed) (i : Slot) : (slotInput P s i).length = 74 := by
  simp [slotInput]

theorem length_prfInput (P : Word) (k : Seed) (m : Req) : (prfInput P k m).length = 112 := by
  simp only [prfInput, List.length_append, Vector.length_toList, FRAME_length]
  rfl

theorem expansion_keys (P : Word) (k : Seed) (T : Table) (p : Profile) (s : Seed) :
    expansion P k T (keyInput p s) (N + 32) = P.toList ++ k.toList := by
  have e : ((keyInput p s).drop 20).take 22 = adrs 0 0 KEYS := by
    unfold keyInput
    rw [List.append_assoc, List.drop_left' (by simp [TAG_length, be]),
      List.take_left' (adrs_length ..)]
  rw [expansion, e, readSlot, dite_eq_left (adrs_length ..), dite_eq_right (not_not.mpr rfl),
    resize_eq (by simp [N]), List.take_of_length_le (by simp [N])]

theorem expansion_slot (P : Word) (k : Seed) (T : Table) (s : Seed) (i : Slot) {n : ℕ}
    (hn : n ≤ 20480) : expansion P k T (slotInput P s i) n = (T i).toList.take n := by
  have e : ((slotInput P s i).drop 20).take 22 = i.val.toList := by
    rw [slotInput, List.append_assoc, List.drop_left' (Vector.length_toList ..),
      List.take_left' (Vector.length_toList ..)]
  rw [expansion, e, readSlot, dite_eq_left (Vector.length_toList ..), dite_eq_left i.property]
  have v : (⟨vec i.val.toList (Vector.length_toList ..), by simpa using i.property⟩ : Slot)
      = i := by apply Subtype.ext; apply Vector.toList_inj.mp; simp
  rw [v, resize_eq (by simpa using hn)]

theorem withBases_prf (H : Hash) (R : Bases) (P : Word) (k : Seed) (m : Req) :
    (withBases H R (prfInput P k m)).take N = (R m).toList := by
  have e : (prfInput P k m).drop 72 = m.toList := by
    rw [prfInput, List.drop_left' (by simp [FRAME_length])]
  have em : vec ((prfInput P k m).drop 72) (n := MSG_LEN)
      (by rw [e, Vector.length_toList]) = m := Vector.toList_inj.mp (by simp [e])
  rw [withBases, dite_eq_left (length_prfInput ..), em, N,
    List.take_left' (show (R m).toList.length = 20 from Vector.length_toList)]

/-- Conditions on the actual calls needed to replace the expansion material and the PRF.
No relation on SHAKE at another seed, and no public disclosure of the PRF key. -/
structure Matches (p : Profile) (s : Seed) (H : Hashes Id) (G : Hash) (P : Word)
    (k k' : Seed) (T : Table) : Prop where
  keys : (H.shake256 (keyInput p s) (N + 32)).run = P.toList ++ k.toList
  slots : ∀ i n, n ≤ 20480 → (H.shake256 (slotInput P s i) n).run = (T i).toList.take n
  same : ∀ x : Bytes, x.length ≠ 112 → (H.keccak256 x).run = G x
  length : ∀ x, (G x).length = 32
  bases : ∀ m, ((H.keccak256 (prfInput P k m)).run).take N = (G (prfInput P k' m)).take N

end leanSphincs.QuantumGame.Private
