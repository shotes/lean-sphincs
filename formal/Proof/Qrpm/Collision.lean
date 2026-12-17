module

public import Proof.Qrpm.Support

@[expose] public section

/-! Probability that the source of the swapped edges is not `Good`. Generic: a uniform table
collides on an ordered pair with probability `1/|S|`, and one fixed coordinate meets an event
with its probability under the uniform state. SHAKE: distinct first inputs differ in their key
or slot bytes and all first inputs have zero capacity, so a collision of the source needs a
collision of the table or a table output of zero capacity. PRF: the source is a fixed
injection. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private
open scoped ENNReal

section Generic

variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [Nonempty S]

theorem avg_coord (j : J) (f : S → ℝ≥0∞) : avg (fun v : J → S ↦ f (v j)) = avg f :=
  (avg_restrict (D := Unit) ⟨fun _ ↦ j, fun _ _ _ ↦ rfl⟩ (fun w ↦ f (w ()))).trans
    (avg_equiv (Equiv.funUnique Unit S) f)

theorem avg_pair {a b : J} (h : a ≠ b) :
    avg (fun v : J → S ↦ flag (v a = v b)) = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  let r : Bool ↪ J := ⟨fun t ↦ cond t b a, by
    intro x y e
    cases x <;> cases y
    · rfl
    · exact absurd e h
    · exact absurd e.symm h
    · rfl⟩
  calc _ = avg (fun w : Bool → S ↦ flag (w false = w true)) :=
        avg_restrict r (fun w : Bool → S ↦ flag (w false = w true))
    _ = avg (fun x : S × S ↦ flag (x.1 = x.2)) :=
        avg_equiv (Equiv.boolArrowEquivProd S) (fun x ↦ flag (x.1 = x.2))
    _ = _ := by
      rw [avg_prod]
      exact (avg_congr fun t ↦ (avg_congr fun s ↦ congrArg flag (propext eq_comm)).trans
        (avg_flag_point t)).trans (avg_const _)

theorem avg_not_injective :
    avg (fun v : J → S ↦ flag (¬Function.Injective v)) ≤
      (Fintype.card J : ℝ≥0∞) ^ 2 * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hp (x : J × J) : avg (fun v : J → S ↦ flag (x.1 ≠ x.2 ∧ v x.1 = v x.2)) ≤
      (Fintype.card S : ℝ≥0∞)⁻¹ := by
    by_cases e : x.1 = x.2
    · exact avg_le fun v ↦ by rw [flag_false fun h ↦ h.1 e]; exact zero_le
    · exact (avg_mono fun v ↦ flag_mono fun h ↦ h.2).trans_eq (avg_pair e)
  have h := avg_flag_list (Finset.univ : Finset (J × J)).toList _ hp
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at h
  refine le_trans (avg_mono fun v ↦ flag_mono fun hv ↦ ?_) h
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.mp hv
  exact ⟨(a, b), Finset.mem_toList.mpr (Finset.mem_univ _), n, e⟩

theorem avg_exists_coord (P : S → Prop) :
    avg (fun v : J → S ↦ flag (∃ j, P (v j))) ≤
      (Fintype.card J : ℝ≥0∞) * avg (fun x ↦ flag (P x)) := by
  have h := avg_flag_list (Finset.univ : Finset J).toList (fun j (v : J → S) ↦ P (v j))
    fun j ↦ (avg_coord j fun x ↦ flag (P x)).le
  rw [Finset.length_toList, Finset.card_univ] at h
  refine le_trans (avg_mono fun v ↦ flag_mono fun hv ↦ ?_) h
  obtain ⟨j, hj⟩ := hv
  exact ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), hj⟩

/-- A source that is injective whenever the table is injective and avoids `Z`. -/
theorem avg_collision (u : (J → S) → J → S) (Z : S → Prop)
    (hu : ∀ v, Function.Injective v → (∀ j, ¬Z (v j)) → Function.Injective (u v)) :
    avg (fun v ↦ flag (¬Good (u v) v)) ≤
      (Fintype.card J : ℝ≥0∞) ^ 2 * (Fintype.card S : ℝ≥0∞)⁻¹ +
        (Fintype.card J : ℝ≥0∞) * avg (fun x ↦ flag (Z x)) := by
  refine le_trans (avg_mono fun v ↦ flag_mono fun hn ↦ ?_)
    (avg_flag_union.trans (add_le_add avg_not_injective (avg_exists_coord Z)))
  by_contra hc
  rw [not_or, not_not, not_exists] at hc
  exact hn ⟨hu v hc.1 hc.2, hc.1⟩

end Generic

/-! ## Keccak states -/

abbrev zeroCap : Cap := Vector.replicate 64 0

theorem card_state : Fintype.card KeccakState = 2 ^ 1600 :=
  (Fintype.card_congr Lanes.stateEquiv).trans Transfer.card_kState

theorem cap_firstShake (x : Bytes) : (rateEquiv (firstShake x)).2 = zeroCap := by
  change (Lanes.stateEquiv (leanSphincs.Quantum.Layout.firstInput _ x)).2 = _
  rw [Lanes.stateEquiv_apply, leanSphincs.Quantum.Layout.toRpm_firstInput]
  rfl

theorem avg_zeroCap :
    avg (fun x : KeccakState ↦ flag ((rateEquiv x).2 = zeroCap)) = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  refine (avg_equiv rateEquiv (fun y : Rate × Cap ↦ flag (y.2 = zeroCap))).trans ?_
  rw [avg_prod]
  refine (avg_congr fun _ ↦ avg_flag_point zeroCap).trans ?_
  rw [avg_const, Transfer.card_kCap, Nat.cast_pow, Nat.cast_ofNat]

theorem slotBytes_keyInput (p : Profile) (s : Seed) :
    ((keyInput p s).drop 20).take 22 = adrs 0 0 KEYS := by
  unfold keyInput
  rw [List.append_assoc, List.drop_left' (by simp [TAG_length, be]),
    List.take_left' (adrs_length ..)]

theorem slotBytes_slotInput (P : Word) (s : Seed) (i : Slot) :
    ((slotInput P s i).drop 20).take 22 = i.val.toList := by
  rw [slotInput, List.append_assoc, List.drop_left' (Vector.length_toList ..),
    List.take_left' (Vector.length_toList ..)]

theorem firstShake_key_ne_slot (p : Profile) (s : Seed) (P : Word) (i : Slot) :
    firstShake (keyInput p s) ≠ firstShake (slotInput P s i) := fun h ↦ by
  have e := congrArg (fun x : Bytes ↦ (x.drop 20).take 22)
    (firstShake_inj (by rw [length_keyInput]; decide) (by rw [length_slotInput]; decide) h)
  simp only [slotBytes_keyInput, slotBytes_slotInput] at e
  exact i.property e.symm

theorem firstShake_slot_inj {P : Word} {s : Seed} {i i' : Slot}
    (h : firstShake (slotInput P s i) = firstShake (slotInput P s i')) : i = i' := by
  have e := congrArg (fun x : Bytes ↦ (x.drop 20).take 22)
    (firstShake_inj (by rw [length_slotInput]; decide) (by rw [length_slotInput]; decide) h)
  simp only [slotBytes_slotInput] at e
  exact Subtype.ext (Vector.toList_inj.mp e)

/-! ## SHAKE -/

/-- The SHAKE source is injective on injective tables without zero-capacity outputs. -/
theorem shakeSource_injective (p : Profile) (s : Seed) {v : Edge → KeccakState}
    (hv : Function.Injective v) (hz : ∀ e, ¬(rateEquiv (v e)).2 = zeroCap) :
    Function.Injective (shakeSource p s v) := by
  have cap {x : Bytes} {e : Edge} (h : firstShake x = v e) : False :=
    hz e (by rw [← h]; exact cap_firstShake x)
  intro a b h
  rcases a with _ | ⟨i, j⟩ <;> rcases b with _ | ⟨i', j'⟩
  · rfl
  · simp only [shakeSource] at h
    split_ifs at h with hj'
    · exact (firstShake_key_ne_slot p s _ _ h).elim
    · exact (cap h).elim
  · simp only [shakeSource] at h
    split_ifs at h with hj
    · exact (firstShake_key_ne_slot p s _ _ h.symm).elim
    · exact (cap h.symm).elim
  · simp only [shakeSource] at h
    split_ifs at h with hj hj' hj'
    · rw [firstShake_slot_inj h, Fin.ext (hj.trans hj'.symm)]
    · exact (cap h).elim
    · exact (cap h.symm).elim
    · have e := hv h
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
      rw [e.1, Fin.ext (show j.val = j'.val by omega)]

theorem shake_collision (p : Profile) (s : Seed) :
    avg (fun v : Edge → KeccakState ↦ flag (¬Good (shakeSource p s v) v)) ≤
      (Fintype.card Edge : ℝ≥0∞) ^ 2 * (2 ^ 1600 : ℝ≥0∞)⁻¹ +
        (Fintype.card Edge : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have h := avg_collision (shakeSource p s) (fun x ↦ (rateEquiv x).2 = zeroCap)
    fun _ hv hz ↦ shakeSource_injective p s hv hz
  rwa [avg_zeroCap, card_state, Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## PRF -/

theorem firstPrf_injective (P : Word) (k : Seed) : Function.Injective (firstPrf P k) := by
  intro m m' h
  have e := QuantumBridge.absorbOne_inj (by rw [length_prfInput]; omega)
    (by rw [length_prfInput]; omega) h
  unfold prfInput at e
  exact Vector.toList_inj.mp (List.append_cancel_left e)

theorem prf_collision (P : Word) (k : Seed) :
    avg (fun v : Req → KeccakState ↦ flag (¬Good (prfSource P k v) v)) ≤
      (2 ^ 320 : ℝ≥0∞) ^ 2 * (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
  refine (avg_mono (g := fun v : Req → KeccakState ↦ flag (¬Function.Injective v))
    fun v ↦ flag_mono fun hn hv ↦ hn ⟨firstPrf_injective P k, hv⟩).trans
    (avg_not_injective.trans_eq ?_)
  rw [card_req, card_state, Nat.cast_pow, Nat.cast_ofNat]

end leanSphincs.QuantumGame.Qrpm
