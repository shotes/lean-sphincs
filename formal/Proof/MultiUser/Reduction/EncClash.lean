module

public import Proof.MultiUser.Reduction.Event
public import Proof.MultiUser.Reduction.Distinct

@[expose] public section

/-!
# Encodings of users with the same parameter

Two users with the same parameter hash the encodings of a key under the same address: an encoding
of the one could be the first valid encoding of the other, and then the signature of the other
under this key signs what the one signs. A table without such a pair has `NoEncClash`.

In a uniform table, two given users have the same parameter, and a given encoding of the one is
the first valid encoding of the same key of the other, with probability at most `2^-320`: the
parameter and the first `n` bytes of the encoding of the one are uniform given the encodings of the
other, and a key has one first valid encoding. So `NoEncClash` fails with probability at most
`N (N - 1) / 2 · 2 · (|KeyAt| · 2^32) / 2^320` (`average_not_noEncClash_le`).
-/

open ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser.Cover

/-- A coordinate of a uniform table has, along a map of its values that is injective, the value
that the other coordinates name with probability at most one over the number of values, whatever
holds of the other coordinates. -/
theorem average_and_coord_eq_le {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] {β : Type} [DecidableEq β] (x : κ)
    (Q : (∀ c, R c) → Prop) [DecidablePred Q] (f : R x → β) (hf : Function.Injective f)
    (e : (∀ c, R c) → β) (hQ : ∀ T r, Q (Function.update T x r) ↔ Q T)
    (he : ∀ T r, e (Function.update T x r) = e T) :
    average (fun T : ∀ c, R c => if Q T ∧ f (T x) = e T then (1 : ℝ≥0∞) else 0) ≤
      1 / Fintype.card (R x) * average (fun T : ∀ c, R c => if Q T then (1 : ℝ≥0∞) else 0) := by
  rw [← average_average_update_pi x
    fun T : ∀ c, R c => if Q T ∧ f (T x) = e T then (1 : ℝ≥0∞) else 0, average_comm]
  have hpoint : ∀ T : ∀ c, R c,
      average (fun b : R x => if Q (Function.update T x b) ∧
          f (Function.update T x b x) = e (Function.update T x b) then (1 : ℝ≥0∞) else 0) ≤
        1 / Fintype.card (R x) * (if Q T then 1 else 0) := by
    intro T
    simp only [Function.update_self, hQ, he]
    by_cases h : Q T
    · simp only [h, true_and, ite_true, mul_one]
      exact average_ite_eq_le f hf _
    · simp only [h, false_and, ite_false, mul_zero]
      exact (average_const 0).le
  refine (average_mono hpoint).trans (le_of_eq ?_)
  rw [average_const_mul]

variable [Params] {N : ℕ}

/-! ## The first valid encoding of a key in a table -/

/-- A key has one first valid encoding. -/
theorem FirstValidT.unique {T : Table N} {u : Fin N} {key : KeyAt} {c c' : Counter}
    (h : FirstValidT T u key c) (h' : FirstValidT T u key c') : c = c' := by
  have hlt : ∀ {a a' : Counter}, FirstValidT T u key a → FirstValidT T u key a' →
      ¬ a.toNat < a'.toNat := by
    intro a a' ha ha' hlt
    have h0 := ha'.2 a.toNat hlt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h0
    exact h0 ha.1
  exact BitVec.eq_of_toNat_eq (by
    have h1 := hlt h h'
    have h2 := hlt h' h
    omega)

/-- The first valid encoding of a key depends on the encodings of the key only. -/
theorem firstValidT_update {T : Table N} {u : Fin N} {key : KeyAt} {c : Counter} {x : Coord N}
    (hx : ∀ k, encC u key k ≠ x) (r : Val x) :
    FirstValidT (Function.update T x r) u key c ↔ FirstValidT T u key c := by
  have hne : ∀ k, encLoT (Function.update T x r) u key k = encLoT T u key k :=
    fun k => Function.update_of_ne (hx k) _ _
  unfold FirstValidT
  simp only [hne]

/-- A key has a first valid encoding at one counter at most. -/
theorem sum_average_firstValidT_le (u : Fin N) (key : KeyAt) :
    ∑ c : Counter, average (fun T : Table N =>
      if FirstValidT T u key c then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  classical
  rw [← average_sum_finset]
  refine average_le_of_le fun T => ?_
  exact sum_le_of_unique _ _ (fun c => by split_ifs <;> simp) fun c c' hc hc' =>
    FirstValidT.unique (by_contra fun h => hc (ite_eq_right h))
      (by_contra fun h => hc' (ite_eq_right h))

/-! ## Two users, a key and two counters -/

theorem encC_ne_paramC (u v : Fin N) (key : KeyAt) (k : Counter) : encC u key k ≠ paramC v :=
  fun h => paramC_ne_encC v u key k h.symm

/-- **Two users have the same parameter, and an encoding of the one is the first valid encoding
of the other at a given counter**: the parameter and the encoding of the one are uniform. -/
theorem average_encClash_term_le {u v : Fin N} (huv : u ≠ v) (key : KeyAt) (c c' : Counter) :
    average (fun T : Table N =>
        if param T u = param T v ∧ FirstValidT T u key c ∧
          encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0) ≤
      1 / 2 ^ 160 * (1 / 2 ^ 160 * average (fun T : Table N =>
        if FirstValidT T u key c then (1 : ℝ≥0∞) else 0)) := by
  have hne : ∀ k, encC u key k ≠ encC v key c' := fun k h => huv (encC_inj h).1
  have hparuv : paramC (N := N) u ≠ paramC v :=
    fun h => huv (congrArg Prod.fst (congrArg Prod.fst (Sum.inr.inj h)))
  have h1 := average_and_coord_eq_le (R := Val (N := N)) (encC v key c')
    (fun T => param T u = param T v ∧ FirstValidT T u key c)
    (fun s : Digest => s) Function.injective_id
    (fun T => encLoT T u key c)
    (fun T r => by
      simp only [param, Function.update_of_ne (paramC_ne_encC u v key c'),
        Function.update_of_ne (paramC_ne_encC v v key c'), firstValidT_update hne])
    (fun T r => Function.update_of_ne (hne c) _ _)
  have h2 := average_and_coord_eq_le (R := Val (N := N)) (paramC v)
    (fun T => FirstValidT T u key c)
    (fun s : PublicParameter => s) Function.injective_id
    (fun T => param T u)
    (fun T r => firstValidT_update (fun k => encC_ne_paramC u v key k) r)
    (fun T r => Function.update_of_ne hparuv _ _)
  rw [show (Fintype.card (Val (encC (N := N) v key c')) : ℝ≥0∞) = 2 ^ 160 from
    card_partC_of_width rfl] at h1
  rw [card_paramC] at h2
  refine (average_mono fun T => ite_one_le_of_imp ?_).trans (h1.trans
    (mul_le_mul' le_rfl ((average_mono fun T => ite_one_le_of_imp ?_).trans h2)))
  · exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · exact fun h => ⟨h.2, h.1.symm⟩

/-! ## Two users -/

/-- The clashes of the first valid encodings of the keys of `u` with the encodings of `v`. -/
noncomputable def encClashes (u v : Fin N) (T : Table N) : ℝ≥0∞ :=
  ∑ key : KeyAt, ∑ c' : Counter, ∑ c : Counter,
    if param T u = param T v ∧ FirstValidT T u key c ∧
      encLoT T v key c' = encLoT T u key c then 1 else 0

theorem card_counter : Fintype.card Counter = 2 ^ 32 := Fintype.card_bitVec 32

/-- The clashes of two users, on average: `2^-320` for every encoding of the one. -/
theorem average_encClashes_le {u v : Fin N} (huv : u ≠ v) :
    average (encClashes u v) ≤ Fintype.card KeyAt * 2 ^ 32 * (1 / 2 ^ 160 * (1 / 2 ^ 160)) := by
  classical
  have hterm : ∀ (key : KeyAt) (c' : Counter),
      average (fun T : Table N => ∑ c : Counter,
        if param T u = param T v ∧ FirstValidT T u key c ∧
          encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0) ≤
        1 / 2 ^ 160 * (1 / 2 ^ 160) := by
    intro key c'
    rw [average_sum_finset]
    refine (Finset.sum_le_sum fun c _ => average_encClash_term_le huv key c c').trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (sum_average_firstValidT_le u key))).trans
      (le_of_eq (by rw [mul_one]))
  calc average (encClashes u v)
      = ∑ key : KeyAt, ∑ c' : Counter, average (fun T : Table N =>
          ∑ c : Counter, if param T u = param T v ∧ FirstValidT T u key c ∧
            encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0) := by
        unfold encClashes
        rw [average_sum_finset]
        exact Finset.sum_congr rfl fun key _ => average_sum_finset _ _
    _ ≤ ∑ _key : KeyAt, ∑ _c' : Counter, 1 / 2 ^ 160 * (1 / 2 ^ 160) :=
        Finset.sum_le_sum fun key _ => Finset.sum_le_sum fun c' _ => hterm key c'
    _ = Fintype.card KeyAt * 2 ^ 32 * (1 / 2 ^ 160 * (1 / 2 ^ 160)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_counter, mul_assoc]
        norm_num

/-! ## All users -/

/-- **A uniform table has an encoding of a user that is the first valid encoding of the same key
of another user with the same parameter with probability at most
`N (N - 1) / 2 · 2 · (|KeyAt| · 2^32) / 2^320`.** -/
theorem average_not_noEncClash_le :
    average (fun T : Table N => if NoEncClash T then (0 : ℝ≥0∞) else 1) ≤
      (N * (N - 1) / 2 : ℕ) * (2 * (Fintype.card KeyAt * 2 ^ 32) / 2 ^ 320) := by
  classical
  have hpoint : ∀ T : Table N, (if NoEncClash T then (0 : ℝ≥0∞) else 1) ≤
      ∑ v : Fin N, ∑ u : Fin N,
        (if u < v then encClashes u v T + encClashes v u T else 0) := by
    intro T
    by_cases hT : NoEncClash T
    · rw [ite_eq_left hT]
      exact zero_le
    · rw [ite_eq_right hT]
      obtain ⟨u, v, huv, hP, key, c, c', hfv, heq⟩ : ∃ u v : Fin N, u ≠ v ∧
          param T u = param T v ∧ ∃ (key : KeyAt) (c c' : Counter),
            FirstValidT T u key c ∧ encLoT T v key c' = encLoT T u key c := by
        by_contra hno
        exact hT fun u v huv hP key c c' hfv heq => hno ⟨u, v, huv, hP, key, c, c', hfv, heq⟩
      have hone : (1 : ℝ≥0∞) ≤ encClashes u v T := by
        unfold encClashes
        refine le_trans ?_ (Finset.single_le_sum (f := fun key : KeyAt =>
          ∑ c' : Counter, ∑ c : Counter,
            if param T u = param T v ∧ FirstValidT T u key c ∧
              encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ key))
        refine le_trans ?_ (Finset.single_le_sum (f := fun c' : Counter => ∑ c : Counter,
            if param T u = param T v ∧ FirstValidT T u key c ∧
              encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ c'))
        refine le_trans ?_ (Finset.single_le_sum (f := fun c : Counter =>
            if param T u = param T v ∧ FirstValidT T u key c ∧
              encLoT T v key c' = encLoT T u key c then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ c))
        exact le_of_eq (ite_eq_left ⟨hP, hfv, heq⟩).symm
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin N => ∑ u : Fin N,
          (if u < v then encClashes u v T + encClashes v u T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ v))
        refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin N =>
          (if u < v then encClashes u v T + encClashes v u T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ u))
        rw [ite_eq_left hlt]
        exact hone.trans le_self_add
      · refine le_trans ?_ (Finset.single_le_sum (f := fun w : Fin N => ∑ x : Fin N,
          (if x < w then encClashes x w T + encClashes w x T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin N =>
          (if x < u then encClashes x u T + encClashes u x T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ v))
        rw [ite_eq_left hgt]
        exact hone.trans le_add_self
  have h320 : (1 : ℝ≥0∞) / 2 ^ 160 * (1 / 2 ^ 160) = (2 ^ 320)⁻¹ := by
    simp only [one_div]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]
  refine (average_mono hpoint).trans ?_
  rw [average_sum_finset]
  simp only [average_sum_finset]
  rw [← sum_lt_const N]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · simp only [ite_eq_left huv]
    rw [average_add]
    refine (add_le_add (average_encClashes_le (ne_of_lt huv))
      (average_encClashes_le (ne_of_lt huv).symm)).trans (le_of_eq ?_)
    rw [h320, ← two_mul, div_eq_mul_inv]
    ring
  · simp only [ite_eq_right huv]
    exact (average_const 0).le

end leanSphincs.MultiUser.Core

end
