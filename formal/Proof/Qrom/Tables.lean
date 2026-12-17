module

public import Proof.Quantum.Games.Encoding
public import Proof.Qrom.Bytes
public import Proof.Quantum.Qrom.TableLaw
public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Windows.Landing

@[expose] public section

/-! # Lazy tables of the private SHAKE and PRF material

At a seed `s`, the SHAKE material is read at the cell of `keyInput p s` (position `none`) and at
the cells of `slotInput P s i` (position `some i`), where `P` is decoded from the value at
`none`. At a key `k`, the PRF is read at the cells of `prfInput P k m`. Overwriting a uniform
table at these cells by uniform values gives a uniform table (`avg_fillX`, `avg_fillH`). Every
cell carries its seed (bytes `42..74`), respectively its key (bytes `0..32`), so for a fixed
query only one seed, respectively key, can make the overwritten table answer differently
(`avg_changed_fillX`, `avg_changed_fillH`). -/

namespace leanSphincs.QuantumGame.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom
open scoped ENNReal

/-! ## Generic facts -/

/-- Overwriting the cells of uniform values in a uniform function gives a uniform function. -/
theorem avg_fill {Pos D Y : Type} [Fintype Pos] [DecidableEq Pos] [Fintype D] [DecidableEq D]
    [Fintype Y] [Zero Y] (T : LazyTable Pos D Y) (f : (D → Y) → ℝ≥0∞) :
    avg f = avg fun v : Pos → Y ↦ avg fun H ↦ f (T.fill v v H) := by
  have hs := T.sum_sum_fill fun _ H ↦ f H
  have ha : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, ← Finset.mul_sum]
  rw [hs, nsmul_eq_mul, mul_left_comm, ← mul_assoc _ (Fintype.card (Pos → Y) : ℝ≥0∞),
    ENNReal.inv_mul_cancel ha (ENNReal.natCast_ne_top _), one_mul]

/-- A property holding at no more than one point has probability at most `1 / |S|`. -/
theorem avg_flag_le_inv_card {S : Type} [Fintype S] (P : S → Prop)
    (h : ∀ s s', P s → P s' → s = s') :
    avg (fun s ↦ flag (P s)) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ s, flag (P s) ≤ 1 := by
    by_cases hex : ∃ s₀, P s₀
    · obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.sum_eq_single s₀ (fun b _ hb ↦ flag_false fun hP ↦ hb (h b s₀ hP hs₀))
        (fun hn ↦ absurd (Finset.mem_univ _) hn), flag_true hs₀]
    · rw [Finset.sum_eq_zero fun s _ ↦ flag_false fun hs ↦ hex ⟨s, hs⟩]
      exact zero_le
  calc avg (fun s ↦ flag (P s)) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ * 1 :=
        mul_le_mul_right hsum _
    _ = _ := mul_one _

theorem card_seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 256 := by
  rw [_root_.leanSphincs.Quantum.Windows.card_vector_uInt8, Nat.cast_pow,
    show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- A basis query answered differently by two tables reads a point where they differ. -/
theorem ne_of_oracleEquiv_ne {D Y : Type} [AddCommGroup Y] {G G' : D → Y} (x : D × Y)
    (h : oracleEquiv G x ≠ oracleEquiv G' x) : G' x.1 ≠ G x.1 := fun e ↦
  h (by rw [oracleEquiv_apply, oracleEquiv_apply, e])

/-- Inputs of length `n ≤ 842` from which `f` reads `s`, with address `z`. -/
def Carries (f : Bytes → Bytes) (n : ℕ) (s : Seed) (z : Address) : Prop :=
  ∃ l : Bytes, l.length = n ∧ f l = s.toList ∧ address l = z

theorem Carries.unique {f : Bytes → Bytes} {n : ℕ} (hn : n ≤ 842) {s s' : Seed} {z : Address}
    (h : Carries f n s z) (h' : Carries f n s' z) : s = s' := by
  obtain ⟨l, hl, hs, rfl⟩ := h
  obtain ⟨l', hl', hs', he⟩ := h'
  obtain rfl := address_inj (hl' ▸ hn) (hl ▸ hn) he
  exact Vector.toList_inj.mp (hs.symm.trans hs')

/-! ## Inputs -/

theorem keyInput_window (p : Profile) (s : Seed) :
    ((keyInput p s).drop 20).take 22 = adrs 0 0 KEYS := by
  unfold keyInput
  rw [List.append_assoc, List.drop_left' (by simp [TAG_length, be]),
    List.take_left' (adrs_length ..)]

theorem slotInput_window (P : Word) (s : Seed) (i : Slot) :
    ((slotInput P s i).drop 20).take 22 = i.val.toList := by
  rw [slotInput, List.append_assoc, List.drop_left' (Vector.length_toList ..),
    List.take_left' (Vector.length_toList ..)]

theorem keyInput_seed (p : Profile) (s : Seed) : (keyInput p s).drop 42 = s.toList := by
  rw [keyInput, List.drop_left' (by simp [TAG_length, be, adrs_length])]

theorem slotInput_seed (P : Word) (s : Seed) (i : Slot) : (slotInput P s i).drop 42 = s.toList := by
  rw [slotInput, List.drop_left' (by simp)]

theorem prfInput_key (P : Word) (k : Seed) (m : Req) : (prfInput P k m).take 32 = k.toList := by
  rw [prfInput, List.append_assoc, List.append_assoc, List.take_left' (Vector.length_toList ..)]

theorem prfInput_req (P : Word) (k : Seed) (m : Req) : (prfInput P k m).drop 72 = m.toList := by
  rw [prfInput, List.drop_left' (by simp [FRAME_length])]

/-- The SHAKE inputs at a seed: the key cell and the slot cells under the public seed `P`. -/
def shakeInput (p : Profile) (s : Seed) (P : Word) : Option Slot → Bytes
  | none => keyInput p s
  | some i => slotInput P s i

theorem length_shakeInput (p : Profile) (s : Seed) (P : Word) :
    ∀ o, (shakeInput p s P o).length = 74
  | none => length_keyInput p s
  | some i => length_slotInput P s i

theorem shakeInput_seed (p : Profile) (s : Seed) (P : Word) :
    ∀ o, (shakeInput p s P o).drop 42 = s.toList
  | none => keyInput_seed p s
  | some i => slotInput_seed P s i

/-- The key cell does not read `P`. -/
theorem shakeInput_none (p : Profile) (s : Seed) (P P' : Word) :
    shakeInput p s P none = shakeInput p s P' none := rfl

theorem shakeInput_injective (p : Profile) (s : Seed) (P : Word) :
    Function.Injective (shakeInput p s P) := by
  have w : ∀ o, ((shakeInput p s P o).drop 20).take 22 = o.elim (adrs 0 0 KEYS) (·.val.toList)
    | none => keyInput_window p s
    | some i => slotInput_window P s i
  intro o o' h
  have e := (w o).symm.trans ((congrArg (fun l ↦ (l.drop 20).take 22) h).trans (w o'))
  rcases o with _ | i <;> rcases o' with _ | j
  · rfl
  · exact absurd e.symm j.property
  · exact absurd e i.property
  · exact congrArg some (Subtype.ext (Vector.toList_inj.mp e))

/-! ## SHAKE -/

/-- The SHAKE table at seed `s`: the key cell first, then the slot cells under `Pof (v none)`. -/
noncomputable def shakeTable (p : Profile) (s : Seed) :
    LazyTable (Option Slot) Address ExpansionResponse where
  cell o v := address (shakeInput p s (Pof (v none)) o)
  pre o o' := o = none ∧ o' ≠ none
  wf := by
    have h₀ : Acc (fun o o' : Option Slot ↦ o = none ∧ o' ≠ none) none :=
      ⟨_, fun _ h ↦ absurd rfl h.2⟩
    exact ⟨fun _ ↦ ⟨_, fun _ h ↦ h.1 ▸ h₀⟩⟩
  dep := by
    rintro (_ | i) v v' h
    · exact congrArg address (shakeInput_none p s _ _)
    · exact congrArg (fun P ↦ address (shakeInput p s (Pof P) (some i)))
        (h none ⟨rfl, Option.some_ne_none i⟩)
  inj v o o' h :=
    shakeInput_injective p s _ (address_inj (by rw [length_shakeInput]; omega)
      (by rw [length_shakeInput]; omega) h)

/-- `X` with the SHAKE cells at seed `s` overwritten by `v`. -/
noncomputable def fillX (p : Profile) (s : Seed) (v : Option Slot → ExpansionResponse)
    (X : Address → ExpansionResponse) : Address → ExpansionResponse :=
  (shakeTable p s).fill v v X

theorem fillX_key (p : Profile) (s : Seed) (v : Option Slot → ExpansionResponse)
    (X : Address → ExpansionResponse) : fillX p s v X (address (keyInput p s)) = v none :=
  (shakeTable p s).fill_cell v v X none

theorem fillX_slot (p : Profile) (s : Seed) (v : Option Slot → ExpansionResponse)
    (X : Address → ExpansionResponse) (i : Slot) :
    fillX p s v X (address (slotInput (Pof (v none)) s i)) = v (some i) :=
  (shakeTable p s).fill_cell v v X (some i)

theorem fillX_of_ne {p : Profile} {s : Seed} {v : Option Slot → ExpansionResponse}
    {X : Address → ExpansionResponse} {z : Address} (hk : z ≠ address (keyInput p s))
    (hi : ∀ i, z ≠ address (slotInput (Pof (v none)) s i)) : fillX p s v X z = X z :=
  (shakeTable p s).fill_of_forall_ne fun o ↦ match o with
    | none => hk.symm
    | some i => (hi i).symm

theorem avg_fillX (p : Profile) (s : Seed) (f : (Address → ExpansionResponse) → ℝ≥0∞) :
    avg f = avg fun v ↦ avg fun X ↦ f (fillX p s v X) :=
  avg_fill (shakeTable p s) f

theorem carries_of_fillX_ne {p : Profile} {s : Seed} {v : Option Slot → ExpansionResponse}
    {X : Address → ExpansionResponse} {z : Address} (h : fillX p s v X z ≠ X z) :
    Carries (List.drop 42) 74 s z := by
  by_contra hc
  exact h ((shakeTable p s).fill_of_forall_ne fun o e ↦
    hc ⟨_, length_shakeInput p s _ o, shakeInput_seed p s _ o, e⟩)

/-- For a fixed basis query, at most one seed makes the overwritten SHAKE table answer
differently. -/
theorem avg_changed_fillX (p : Profile) (v : Option Slot → ExpansionResponse)
    (H : Address → DigestResponse) (X : Address → ExpansionResponse) (i : Bool)
    (x : romReg Address i) :
    avg (fun s : Seed ↦ flag (romAct H X i x ≠ romAct H (fillX p s v X) i x)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← card_seed]
  refine avg_flag_le_inv_card _ fun s s' hs hs' ↦ ?_
  cases i with
  | false => exact absurd rfl hs
  | true =>
    exact (carries_of_fillX_ne (ne_of_oracleEquiv_ne x hs)).unique (by omega)
      (carries_of_fillX_ne (ne_of_oracleEquiv_ne x hs'))

/-! ## PRF -/

/-- The PRF table at key `k`: the cells of the requests, in no order. -/
def prfTable (P : Word) (k : Seed) : LazyTable Req Address DigestResponse where
  cell m _ := address (prfInput P k m)
  pre _ _ := False
  wf := ⟨fun _ ↦ ⟨_, fun _ h ↦ h.elim⟩⟩
  dep _ _ _ _ := rfl
  inj _ m m' h := by
    have e := address_inj (by rw [length_prfInput]; omega) (by rw [length_prfInput]; omega) h
    exact Vector.toList_inj.mp ((prfInput_req P k m).symm.trans
      ((congrArg (List.drop 72) e).trans (prfInput_req P k m')))

/-- `H` with the PRF cells at key `k` overwritten by `w`. -/
noncomputable def fillH (P : Word) (k : Seed) (w : Req → DigestResponse)
    (H : Address → DigestResponse) : Address → DigestResponse :=
  (prfTable P k).fill w w H

theorem fillH_prf (P : Word) (k : Seed) (w : Req → DigestResponse)
    (H : Address → DigestResponse) (m : Req) : fillH P k w H (address (prfInput P k m)) = w m :=
  (prfTable P k).fill_cell w w H m

theorem fillH_of_ne {P : Word} {k : Seed} {w : Req → DigestResponse}
    {H : Address → DigestResponse} {z : Address} (h : ∀ m, z ≠ address (prfInput P k m)) :
    fillH P k w H z = H z :=
  (prfTable P k).fill_of_forall_ne fun m ↦ (h m).symm

theorem avg_fillH (P : Word) (k : Seed) (f : (Address → DigestResponse) → ℝ≥0∞) :
    avg f = avg fun w ↦ avg fun H ↦ f (fillH P k w H) :=
  avg_fill (prfTable P k) f

theorem carries_of_fillH_ne {P : Word} {k : Seed} {w : Req → DigestResponse}
    {H : Address → DigestResponse} {z : Address} (h : fillH P k w H z ≠ H z) :
    Carries (List.take 32) 112 k z := by
  by_contra hc
  exact h (fillH_of_ne fun m e ↦
    hc ⟨_, length_prfInput P k m, prfInput_key P k m, e.symm⟩)

/-- For a fixed basis query, at most one key makes the overwritten PRF table answer
differently. -/
theorem avg_changed_fillH (P : Word) (w : Req → DigestResponse) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (i : Bool) (x : romReg Address i) :
    avg (fun k : Seed ↦ flag (romAct H X i x ≠ romAct (fillH P k w H) X i x)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← card_seed]
  refine avg_flag_le_inv_card _ fun k k' hk hk' ↦ ?_
  cases i with
  | false =>
    exact (carries_of_fillH_ne (ne_of_oracleEquiv_ne x hk)).unique (by omega)
      (carries_of_fillH_ne (ne_of_oracleEquiv_ne x hk'))
  | true => exact absurd rfl hk

end leanSphincs.QuantumGame.Qrom
