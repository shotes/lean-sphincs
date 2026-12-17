module

public import Proof.Qrpm.Plan

@[expose] public section

/-! A fixed basis query sees a forced permutation only at the forced points. For the SHAKE
and PRF sources, those points are hit either by guessing the seed (every absorbed input
ends, resp. starts, with it) or by guessing a hidden capacity resp. tail. No uniformity on
the query, and all rates are public. Proved for any `F` moving only forced points. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private
open scoped ENNReal

section Generic

variable {J S : Type}

/-- `F u v π` differs from `π` only on `u`-inputs or `v`-outputs, in both directions. -/
def Confined (F : (J → S) → (J → S) → Equiv.Perm S → Equiv.Perm S) : Prop :=
  (∀ u v π x, π x ≠ F u v π x → (∃ j, u j = x) ∨ ∃ j, v j = π x) ∧
  ∀ u v π y, π.symm y ≠ (F u v π).symm y → (∃ j, u j = π.symm y) ∨ ∃ j, v j = y

end Generic

/-- The input side of a basis query under `π`. -/
def inPoint (π : Equiv.Perm KeccakState) : BasisQuery → KeccakState
  | .forward x => x
  | .inverse y => π.symm y

/-- The output side of a basis query under `π`. -/
def outPoint (π : Equiv.Perm KeccakState) : BasisQuery → KeccakState
  | .forward x => π x
  | .inverse y => y

theorem basis_moved {J : Type}
    {F : (J → KeccakState) → (J → KeccakState) → Equiv.Perm KeccakState →
      Equiv.Perm KeccakState} (hF : Confined F) (u v : J → KeccakState)
    (π : Equiv.Perm KeccakState) (t : BasisQuery)
    (h : basisAnswer π t ≠ basisAnswer (F u v π) t) :
    (∃ j, u j = inPoint π t) ∨ ∃ j, v j = outPoint π t := by
  cases t with
  | forward x => exact hF.1 u v π x h
  | inverse y => exact hF.2 u v π y h

/-! ## Averages of point events -/

section Average

variable {T Z : Type} [Fintype T] [Fintype Z]

theorem avg_flag_point (c : T) : avg (fun t ↦ flag (t = c)) = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [avg, Finset.sum_eq_single c (fun t _ ht ↦ flag_false ht)
    (fun h ↦ absurd (Finset.mem_univ c) h), flag_true rfl, mul_one]

/-- An event holding at most at one point. -/
theorem avg_flag_unique {E : T → Prop} (h : ∀ s s', E s → E s' → s = s') :
    avg (fun s ↦ flag (E s)) ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  by_cases he : ∃ c, E c
  · obtain ⟨c, hc⟩ := he
    exact (avg_mono (g := fun s ↦ flag (s = c)) fun s ↦ flag_mono fun hs ↦ h s c hs hc).trans_eq
      (avg_flag_point c)
  · rw [avg_congr (g := fun _ ↦ 0) fun s ↦ flag_false fun hs ↦ he ⟨s, hs⟩]
    simp [avg]

/-- An event fixing the first coordinate given the second. -/
theorem avg_flag_seed [Nonempty Z] {E : T × Z → Prop}
    (h : ∀ z s s', E (s, z) → E (s', z) → s = s') :
    avg (fun θ ↦ flag (E θ)) ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [avg_prod, avg_comm (fun s z ↦ flag (E (s, z)))]
  exact avg_le fun z ↦ avg_flag_unique (E := fun s ↦ E (s, z)) (h z)

theorem avg_flag_coord {E C : Type} [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (e : E) (c : C) :
    avg (fun z : E → C ↦ flag (z e = c)) = (Fintype.card C : ℝ≥0∞)⁻¹ :=
  calc avg (fun z : E → C ↦ flag (z e = c))
      = avg (fun w : Unit → C ↦ flag (w () = c)) :=
        avg_restrict (D := Unit) ⟨fun _ ↦ e, fun _ _ _ ↦ rfl⟩ (fun w ↦ flag (w () = c))
    _ = avg (fun x : C ↦ flag (x = c)) := avg_equiv (Equiv.funUnique Unit C) (fun x ↦ flag (x = c))
    _ = _ := avg_flag_point c

theorem avg_flag_hidden [Nonempty T] {E C : Type} [Fintype E] [DecidableEq E] [Fintype C]
    [Nonempty C] (e : E) (c : C) :
    avg (fun θ : T × (E → C) ↦ flag (θ.2 e = c)) = (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [avg_prod]
  exact (avg_congr fun _ ↦ avg_flag_coord e c).trans (avg_const _)

/-- Some injectively filled hidden coordinate hits a fixed value. -/
theorem avg_hidden_hit [Nonempty T] {E C X : Type} [Fintype E] [DecidableEq E] [Fintype C]
    [Nonempty C] (fill : E → C → X) (hfill : ∀ e, Function.Injective (fill e)) (x : X) :
    avg (fun θ : T × (E → C) ↦ flag (∃ e, fill e (θ.2 e) = x)) ≤
      Fintype.card E * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have key (e : E) : avg (fun θ : T × (E → C) ↦ flag (fill e (θ.2 e) = x)) ≤
      (Fintype.card C : ℝ≥0∞)⁻¹ := by
    by_cases hx : ∃ c, fill e c = x
    · obtain ⟨c, hc⟩ := hx
      exact (avg_mono (g := fun θ : T × (E → C) ↦ flag (θ.2 e = c)) fun θ ↦
        flag_mono fun h ↦ hfill e (h.trans hc.symm)).trans_eq (avg_flag_hidden e c)
    · exact (avg_mono (g := fun θ : T × (E → C) ↦ flag (θ.2 e = Classical.arbitrary C))
        fun θ ↦ flag_mono fun h ↦ (hx ⟨_, h⟩).elim).trans_eq (avg_flag_hidden e _)
  refine le_trans (avg_mono fun θ ↦ flag_mono fun ⟨e, he⟩ ↦
    ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), he⟩)
    ((avg_flag_list Finset.univ.toList (fun e θ ↦ fill e (θ.2 e) = x) key).trans_eq ?_)
  rw [Finset.length_toList, Finset.card_univ]

end Average

theorem card_bytes (n : ℕ) : (Fintype.card (Vector UInt8 n) : ℝ≥0∞) = 2 ^ (8 * n) := by
  rw [Transfer.card_vector_uInt8, Nat.cast_pow, pow_mul]
  norm_num

theorem card_seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 256 :=
  (card_bytes 32).trans (by norm_num)

theorem card_cap : (Fintype.card Cap : ℝ≥0∞) = 2 ^ 512 :=
  (card_bytes 64).trans (by norm_num)

theorem card_tail : (Fintype.card Tail : ℝ≥0∞) = 2 ^ 1440 :=
  (card_bytes 180).trans (by norm_num)

theorem card_req : (Fintype.card Req : ℝ≥0∞) = 2 ^ 320 :=
  (card_bytes MSG_LEN).trans (by norm_num [MSG_LEN])

/-! ## Absorbed inputs fix the seed -/

/-- Some first SHAKE block of the seed `s` (with expansion key `P`) is the state `a`. -/
def Absorbs (p : Profile) (s : Seed) (P : Word) (a : KeccakState) : Prop :=
  firstShake (keyInput p s) = a ∨ ∃ i, firstShake (slotInput P s i) = a

theorem drop_keyInput (p : Profile) (s : Seed) : (keyInput p s).drop 42 = s.toList := by
  unfold keyInput
  rw [List.drop_left' (by simp [TAG_length, be, adrs_length])]

theorem drop_slotInput (P : Word) (s : Seed) (i : Slot) :
    (slotInput P s i).drop 42 = s.toList := by
  unfold slotInput
  rw [List.drop_left' (by simp)]

theorem take_prfInput (P : Word) (k : Seed) (m : Req) : (prfInput P k m).take 32 = k.toList := by
  unfold prfInput
  rw [List.append_assoc, List.append_assoc, List.take_left' (Vector.length_toList ..)]

theorem firstShake_inj {x y : Bytes} (hx : x.length < 136) (hy : y.length < 136)
    (h : firstShake x = firstShake y) : x = y :=
  (Quantum.Layout.firstBlock_inj_of_lt (by decide : Keccak.shakePadFirst ≠ 0)
    (by decide : Keccak.shakePadFirst ≠ 0) hx hy (Quantum.Layout.firstInput_inj.mp h)).1

theorem exists_absorbed {p : Profile} {s : Seed} {P : Word} {a : KeccakState}
    (h : Absorbs p s P a) : ∃ x : Bytes, x.length < 136 ∧ x.drop 42 = s.toList ∧ firstShake x = a := by
  rcases h with h | ⟨i, h⟩
  · exact ⟨_, by rw [length_keyInput]; omega, drop_keyInput p s, h⟩
  · exact ⟨_, by rw [length_slotInput]; omega, drop_slotInput P s i, h⟩

theorem absorbs_unique {p : Profile} {s s' : Seed} {P : Word} {a : KeccakState}
    (h : Absorbs p s P a) (h' : Absorbs p s' P a) : s = s' := by
  obtain ⟨x, hx, ex, fx⟩ := exists_absorbed h
  obtain ⟨y, hy, ey, fy⟩ := exists_absorbed h'
  rw [firstShake_inj hx hy (fx.trans fy.symm), ey] at ex
  exact Vector.toList_inj.mp ex.symm

theorem firstPrf_unique {P : Word} {k k' : Seed} {m m' : Req} {a : KeccakState}
    (h : firstPrf P k m = a) (h' : firstPrf P k' m' = a) : k = k' := by
  have e := QuantumBridge.absorbOne_inj (by rw [length_prfInput]; omega)
    (by rw [length_prfInput]; omega) (h.trans h'.symm)
  have := congrArg (List.take 32) e
  rw [take_prfInput, take_prfInput] at this
  exact Vector.toList_inj.mp this

/-! ## Support bounds -/

theorem fillRate_injective (r : Edge → Rate) (e : Edge) :
    Function.Injective fun c : Cap ↦ rateEquiv.symm (r e, c) :=
  fun _ _ h ↦ congrArg Prod.snd (rateEquiv.symm.injective h)

theorem fillHead_injective (r : Bases) (m : Req) :
    Function.Injective fun c : Tail ↦ headEquiv.symm (r m, c) :=
  fun _ _ h ↦ congrArg Prod.snd (headEquiv.symm.injective h)

/-- A SHAKE source point is absorbed from the seed or an earlier hidden output. -/
theorem shakeSource_hit {p : Profile} {s : Seed} {v : Edge → KeccakState} {a : KeccakState}
    (h : ∃ j, shakeSource p s v j = a) : Absorbs p s (visibleP v) a ∨ ∃ e, v e = a := by
  obtain ⟨j, h⟩ := h
  rcases j with _ | ⟨i, j⟩
  · exact Or.inl (Or.inl h)
  · simp only [shakeSource] at h
    split_ifs at h
    · exact Or.inl (Or.inr ⟨i, h⟩)
    · exact Or.inr ⟨_, h⟩

theorem shake_support_of
    {F : (Edge → KeccakState) → (Edge → KeccakState) → Equiv.Perm KeccakState →
      Equiv.Perm KeccakState} (hF : Confined F) (p : Profile) (r : Edge → Rate)
    (π : Equiv.Perm KeccakState) (t : BasisQuery) :
    avg (fun θ : Seed × (Edge → Cap) ↦ flag (basisAnswer π t ≠
      basisAnswer (F (shakeSource p θ.1 (fillRate r θ.2)) (fillRate r θ.2) π) t)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ + 2 * (Fintype.card Edge : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have step := avg_mono (g := fun θ : Seed × (Edge → Cap) ↦
      flag (Absorbs p θ.1 (visibleP (fillRate r θ.2)) (inPoint π t) ∨
        (∃ e, fillRate r θ.2 e = inPoint π t) ∨ ∃ e, fillRate r θ.2 e = outPoint π t))
    fun θ ↦ flag_mono fun h ↦ by
      rcases basis_moved hF _ _ π t h with h | h
      · rcases shakeSource_hit h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hs : avg (fun θ : Seed × (Edge → Cap) ↦
      flag (Absorbs p θ.1 (visibleP (fillRate r θ.2)) (inPoint π t))) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
    (avg_flag_seed (E := fun θ : Seed × (Edge → Cap) ↦
      Absorbs p θ.1 (visibleP (fillRate r θ.2)) (inPoint π t))
      fun _ _ _ ↦ absorbs_unique).trans_eq (by rw [card_seed])
  have hv (x : KeccakState) : avg (fun θ : Seed × (Edge → Cap) ↦
      flag (∃ e, fillRate r θ.2 e = x)) ≤ (Fintype.card Edge : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ :=
    (avg_hidden_hit _ (fillRate_injective r) x).trans_eq (by rw [card_cap])
  refine step.trans (avg_flag_union.trans (add_le_add hs (avg_flag_union.trans
    (add_le_add (hv _) (hv _))))) |>.trans_eq ?_
  rw [two_mul, add_mul]

theorem prf_support_of
    {F : (Req → KeccakState) → (Req → KeccakState) → Equiv.Perm KeccakState →
      Equiv.Perm KeccakState} (hF : Confined F) (P : Word) (r : Bases)
    (π : Equiv.Perm KeccakState) (t : BasisQuery) :
    avg (fun θ : Seed × (Req → Tail) ↦ flag (basisAnswer π t ≠
      basisAnswer (F (prfSource P θ.1 (fillHead r θ.2)) (fillHead r θ.2) π) t)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 320 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹ := by
  have step := avg_mono (g := fun θ : Seed × (Req → Tail) ↦
      flag ((∃ m, firstPrf P θ.1 m = inPoint π t) ∨ ∃ m, fillHead r θ.2 m = outPoint π t))
    fun θ ↦ flag_mono fun h ↦ basis_moved hF _ _ π t h
  have hs : avg (fun θ : Seed × (Req → Tail) ↦
      flag (∃ m, firstPrf P θ.1 m = inPoint π t)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ :=
    (avg_flag_seed (E := fun θ : Seed × (Req → Tail) ↦ ∃ m, firstPrf P θ.1 m = inPoint π t)
      fun _ _ _ ⟨_, h⟩ ⟨_, h'⟩ ↦ firstPrf_unique h h').trans_eq (by rw [card_seed])
  have hv : avg (fun θ : Seed × (Req → Tail) ↦ flag (∃ m, fillHead r θ.2 m = outPoint π t)) ≤
      (2 ^ 320 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹ :=
    (avg_hidden_hit _ (fillHead_injective r) _).trans_eq (by rw [card_req, card_tail])
  exact step.trans (avg_flag_union.trans (add_le_add hs hv))

end leanSphincs.QuantumGame.Qrpm
