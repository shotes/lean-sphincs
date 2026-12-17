module

public import Proof.Quantum.Windows.Defs

@[expose] public section

/-!
# Standard landing: 10 bits of the digest

A digest of at least 27 bytes lands in the first `2^10` top leaves exactly when the low bit of
byte 22, all of byte 23 and the high bit of byte 24 vanish (`lands_ten_iff`): `128 · 1 · 128` of
the `2^24` values of these three bytes. Hence exactly `1023/1024` of all byte vectors miss:
`1023 · 2^(8 n - 10)` of the `256^n` vectors of `n = 32` (the digest) or `n = 136` (a rate) bytes.
-/

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec

theorem take_four_drop (d : Bytes) (i : ℕ) (h : i + 4 ≤ d.length) :
    (d.drop i).take 4 = [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0, d.getD (i + 3) 0] := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 ↦ ?_
  simp only [List.length_cons, List.length_nil] at h2
  rw [List.getElem_take, List.getElem_drop]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.getD_eq_getElem?_getD, show i < d.length by omega,
      show i + 1 < d.length by omega, show i + 2 < d.length by omega,
      show i + 3 < d.length by omega]

/-- The standard landing condition on the bytes of a digest. -/
theorem lands_ten_iff (d : Bytes) (hd : 27 ≤ d.length) :
    Lands 10 d ↔ (d.getD 22 0).toNat % 2 = 0 ∧ (d.getD 23 0).toNat = 0 ∧
      (d.getD 24 0).toNat < 128 := by
  simp only [Lands, digestIndex, position, LAYERS, take_four_drop d 22 (by omega), toNat,
    List.foldl_cons, List.foldl_nil, List.take_succ_cons, List.take_zero, List.sum_cons,
    List.sum_nil, List.getD_cons_succ, List.getD_cons_zero]
  have h0 := (d.getD 22 0).toNat_lt
  have h1 := (d.getD 23 0).toNat_lt
  have h2 := (d.getD 24 0).toNat_lt
  have h3 := (d.getD 25 0).toNat_lt
  generalize (d.getD 22 0).toNat = a at *
  generalize (d.getD 23 0).toNat = b at *
  generalize (d.getD 24 0).toNat = c at *
  generalize (d.getD 25 0).toNat = e at *
  generalize (d.getD 26 0).toNat = f
  norm_num
  omega

/-! ### Counting byte vectors -/

/-- The condition that byte `k` of a landing digest satisfies. -/
def LandsByte (k : ℕ) (b : UInt8) : Prop :=
  (k = 22 → b.toNat % 2 = 0) ∧ (k = 23 → b.toNat = 0) ∧ (k = 24 → b.toNat < 128)

instance (k : ℕ) : DecidablePred (LandsByte k) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The number of values of byte `k` of a landing digest. -/
def landsCount (k : ℕ) : ℕ :=
  if k = 22 then 128 else if k = 23 then 1 else if k = 24 then 128 else 256

/-- A subtype count as a filter count, stated symbolically. -/
theorem card_filter_eq {S : Type} [Fintype S] (q : S → Prop) [DecidablePred q] {c : ℕ}
    (h : Fintype.card {s // q s} = c) : (Finset.univ.filter q).card = c := by
  rw [← h, Fintype.card_subtype]

theorem card_uInt8 : Fintype.card UInt8 = 256 := by decide +kernel

theorem card_landsByte (k : ℕ) : Fintype.card {b // LandsByte k b} = landsCount k := by
  by_cases h22 : k = 22
  · subst h22; decide +kernel
  by_cases h23 : k = 23
  · subst h23; decide +kernel
  by_cases h24 : k = 24
  · subst h24; decide +kernel
  have hall : ∀ b, LandsByte k b :=
    fun _ ↦ ⟨fun h ↦ absurd h h22, fun h ↦ absurd h h23, fun h ↦ absurd h h24⟩
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), card_uInt8]
  simp [landsCount, h22, h23, h24]

/-- The vectors whose bytes all satisfy a per-position condition. -/
theorem card_vector_forall (n : ℕ) (p : ℕ → UInt8 → Prop) [∀ k, DecidablePred (p k)] :
    Fintype.card {v : Vector UInt8 n // ∀ i : Fin n, p i v[i]} =
      ∏ i : Fin n, Fintype.card {b // p i b} := by
  rw [← Fintype.card_pi]
  exact Fintype.card_congr ((Equiv.subtypeEquiv (arrayVectorEquivFin UInt8 n) fun _ ↦ Iff.rfl).trans
    Equiv.subtypePiEquivPi)

theorem lands_ten_vector_iff {n : ℕ} (hn : 27 ≤ n) (v : Vector UInt8 n) :
    Lands 10 v.toList ↔ ∀ i : Fin n, LandsByte i v[i] := by
  have e : ∀ k (hk : k < n), v.toList.getD k 0 = v[k] := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [lands_ten_iff _ (by simpa using hn), e 22 (by omega), e 23 (by omega), e 24 (by omega)]
  constructor
  · rintro ⟨h22, h23, h24⟩ i
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have : i = ⟨22, by omega⟩ := Fin.ext h
      rw [this]; exact h22
    · have : i = ⟨23, by omega⟩ := Fin.ext h
      rw [this]; exact h23
    · have : i = ⟨24, by omega⟩ := Fin.ext h
      rw [this]; exact h24
  · intro h
    exact ⟨(h ⟨22, by omega⟩).1 rfl, (h ⟨23, by omega⟩).2.1 rfl, (h ⟨24, by omega⟩).2.2 rfl⟩

theorem card_vector_uInt8 (n : ℕ) : Fintype.card (Vector UInt8 n) = 256 ^ n := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 n), Fintype.card_fun, Fintype.card_fin,
    card_uInt8]

/-- The vectors of `n ≥ 27` bytes that land, counted position by position. -/
theorem card_lands_vector {n : ℕ} (hn : 27 ≤ n) :
    Fintype.card {v : Vector UInt8 n // Lands 10 v.toList} = ∏ i : Fin n, landsCount i := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (lands_ten_vector_iff hn)),
    card_vector_forall]
  exact Finset.prod_congr rfl fun i _ ↦ card_landsByte i

theorem prod_lands_32 : (∏ i : Fin 32, landsCount i : ℕ) = 2 ^ 246 := by
  decide +kernel

theorem prod_lands_136 : (∏ i : Fin 136, landsCount i : ℕ) = 2 ^ 1078 := by
  decide +kernel

/-- `256^n = 1024 · 2^r` from `8 n = 10 + r`, without evaluating either power. -/
theorem pow_256_eq {n r : ℕ} (h : 8 * n = 10 + r) : 256 ^ n = 1024 * 2 ^ r := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, h, pow_add]
  norm_num

/-- The vectors of `n ≥ 27` bytes that miss, given the count `2^r = 256^n / 1024` of the landing
ones. Stated for a symbolic length, so that no instance on a concrete vector type is ever
unfolded. -/
theorem card_miss_vector {n r : ℕ} (hn : 27 ≤ n) (hnr : 256 ^ n = 1024 * 2 ^ r)
    (hprod : (∏ i : Fin n, landsCount i : ℕ) = 2 ^ r) :
    Fintype.card {v : Vector UInt8 n // ¬ Lands 10 v.toList} = 1023 * 2 ^ r := by
  rw [Fintype.card_subtype_compl, card_lands_vector hn, card_vector_uInt8, hprod, hnr]
  omega

/-- Exactly `1023/1024` of the 32-byte digests miss. -/
theorem card_miss_digest :
    Fintype.card {v : Vector UInt8 32 // ¬ Lands 10 v.toList} = 1023 * 2 ^ 246 :=
  card_miss_vector (by norm_num) (pow_256_eq (by norm_num)) prod_lands_32

/-- Exactly `1023/1024` of the 136-byte rates miss (the digest is their first 32 bytes). -/
theorem card_miss_rate :
    Fintype.card {v : Vector UInt8 136 // ¬ Lands 10 v.toList} = 1023 * 2 ^ 1078 :=
  card_miss_vector (by norm_num) (pow_256_eq (by norm_num)) prod_lands_136

end leanSphincs.Quantum.Windows
