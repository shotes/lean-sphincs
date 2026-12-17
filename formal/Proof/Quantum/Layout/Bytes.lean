module

public import Scheme.Spec

@[expose] public section

/-!
# Big-endian fields and addresses

`Spec.be w x` is `x mod 256^w` on `w` bytes (`toNat_be`), so it is injective below `256^w`
(`be_inj`), and the 22-byte address `Spec.adrs` determines its six in-range fields (`adrs_inj`).
-/

namespace leanSphincs.Quantum.Layout

open leanSphincs.Spec

theorem length_be (w x : ℕ) : (be w x).length = w := by simp [be]

theorem length_adrs (l t ty kp w2 w3 : ℕ) : (adrs l t ty kp w2 w3).length = 22 := by
  simp [adrs, length_be]

theorem length_FRAME : FRAME.length = 20 := by decide +kernel

theorem length_TAG : TAG.length = 11 := by decide +kernel

theorem toNat_foldl (l : Bytes) (n : ℕ) :
    l.foldl (fun n byte ↦ 256 * n + byte.toNat) n = n * 256 ^ l.length + toNat l := by
  induction l generalizing n with
  | nil => simp [toNat]
  | cons b l ih =>
    simp only [toNat, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + b.toNat)]
    ring

theorem toNat_cons (b : UInt8) (l : Bytes) : toNat (b :: l) = b.toNat * 256 ^ l.length + toNat l := by
  rw [toNat, List.foldl_cons, toNat_foldl]
  simp

theorem be_succ (w x : ℕ) : be (w + 1) x = (x / 256 ^ w).toUInt8 :: be w x := by
  simp [be, List.range_succ]

/-- `be w x` is `x mod 256^w`. -/
theorem toNat_be (w x : ℕ) : toNat (be w x) = x % 256 ^ w := by
  induction w with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ w ih =>
    rw [be_succ, toNat_cons, ih, length_be, Nat.mod_pow_succ]
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    ring

theorem be_inj {w x y : ℕ} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : be w x = be w y) : x = y := by
  have := congrArg toNat h
  rwa [toNat_be, toNat_be, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- The fields of an address fit their widths: layer and type one byte, tree eight, the key pair and
the two words four. -/
def AdrsRange (layer tree typ keypair word2 word3 : ℕ) : Prop :=
  layer < 256 ∧ tree < 256 ^ 8 ∧ typ < 256 ∧ keypair < 256 ^ 4 ∧ word2 < 256 ^ 4 ∧ word3 < 256 ^ 4

/-- An address determines its in-range fields. -/
theorem adrs_inj {l t ty kp w2 w3 l' t' ty' kp' w2' w3' : ℕ} (hr : AdrsRange l t ty kp w2 w3)
    (hr' : AdrsRange l' t' ty' kp' w2' w3')
    (h : adrs l t ty kp w2 w3 = adrs l' t' ty' kp' w2' w3') :
    l = l' ∧ t = t' ∧ ty = ty' ∧ kp = kp' ∧ w2 = w2' ∧ w3 = w3' := by
  obtain ⟨hl, ht, hty, hkp, hw2, hw3⟩ := hr
  obtain ⟨hl', ht', hty', hkp', hw2', hw3'⟩ := hr'
  simp only [adrs] at h
  obtain ⟨h, h6⟩ := List.append_inj' h (by simp [length_be])
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [length_be])
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [length_be])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [length_be])
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [length_be])
  exact ⟨be_inj (by simpa using hl) (by simpa using hl') h1, be_inj ht ht' h2,
    be_inj (by simpa using hty) (by simpa using hty') h3, be_inj hkp hkp' h4, be_inj hw2 hw2' h5,
    be_inj hw3 hw3' h6⟩

/-- The type byte of an address, byte 9. -/
theorem getElem?_adrs_9 (l t ty kp w2 w3 : ℕ) : (adrs l t ty kp w2 w3)[9]? = some ty.toUInt8 := by
  simp [adrs, be]

end leanSphincs.Quantum.Layout
