module

public import Proof.Quantum.Windows.Landing
public import Proof.Quantum.Sampling.Permutation
public import Proof.Quantum.Sampling.Function

@[expose] public section

/-!
# The randomizer cutoff: a union over all windows

For a fixed public pair `P ‖ root`, the `H_msg` inputs of one window, `R, R + 1, …, R + L - 1`
modulo `2^160`, are `L` **distinct** 120-byte strings, also across the wraparound. If the hash on
120-byte inputs reads a random object `g` at an injective encoding (`hmsg`), and each `L` distinct
encodings miss together with probability at most `ρ`, then the union over all `2^320` messages and
all `2^160` starts gives `Pr[¬ WindowHit] ≤ 2^480 ρ` (`prob_not_windowHit_le`); a further union
over all `2^160` roots gives `2^640 ρ` (`prob_exists_root_not_windowHit_le`), which also bounds any
root computed from `g` (`prob_not_windowHit_rootOf_le`).

`ρ` is instantiated for a uniform permutation (sampling without replacement, `ρ = (|B|/N)^L`) and
a uniform function (`ρ = (|B|/|β|)^L`), with `Proof/Quantum/Sampling`.
-/

open scoped ENNReal

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec

/-! ### Big-endian randomizers -/

theorem toNat_append_singleton (l : Bytes) (a : UInt8) : toNat (l ++ [a]) = 256 * toNat l + a.toNat := by
  simp [toNat, List.foldl_append]

theorem be_succ (w x : ℕ) : be (w + 1) x = be w (x / 256) ++ [x.toUInt8] := by
  simp only [be, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse,
    List.map_map, List.map_cons, List.map_nil, pow_zero, Nat.div_one]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  simp [pow_succ, Nat.div_div_eq_div_mul, mul_comm]

theorem toNat_be (w x : ℕ) : toNat (be w x) = x % 256 ^ w := by
  induction w generalizing x with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ w ih =>
    have e : x.toUInt8.toNat = x % 256 := rfl
    rw [be_succ, toNat_append_singleton, ih, pow_succ', Nat.mod_mul, e]
    ring

theorem be_inj {w x y : ℕ} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : be w x = be w y) : x = y := by
  have := congrArg toNat h
  rwa [toNat_be, toNat_be, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-! ### The inputs of one window -/

theorem length_FRAME : FRAME.length = 20 := by decide +kernel

theorem length_hmsgInput (R : ℕ) {P root m : Bytes} (hP : P.length = N) (hroot : root.length = N)
    (hm : m.length = MSG_LEN) : (hmsgInput R P root m).length = 120 := by
  simp [hmsgInput, be, hP, hroot, hm, length_FRAME, N, MSG_LEN]

/-- The `H_msg` inputs of the window of `L` randomizers from `R`. -/
def windowInputs (P root m : Bytes) (R L : ℕ) : List Bytes :=
  (List.range L).map fun k ↦ hmsgInput ((R + k) % 2 ^ (8 * N)) P root m

theorem length_windowInputs (P root m : Bytes) (R L : ℕ) : (windowInputs P root m R L).length = L := by
  simp [windowInputs]

/-- Consecutive randomizers modulo `2^160` give distinct inputs, also across the wraparound. -/
theorem windowInputs_nodup (P root m : Bytes) (R : ℕ) {L : ℕ} (hL : L ≤ 2 ^ (8 * N)) :
    (windowInputs P root m R L).Nodup := by
  refine (List.nodup_range).map_on fun k hk k' hk' h ↦ ?_
  rw [List.mem_range] at hk hk'
  simp only [hmsgInput, List.append_left_inj] at h
  have hM : (2 : ℕ) ^ (8 * N) = 256 ^ N := by rw [pow_mul]; rfl
  have e := be_inj (by rw [← hM]; exact Nat.mod_lt _ (by positivity))
    (by rw [← hM]; exact Nat.mod_lt _ (by positivity)) h
  have := Nat.ModEq.add_left_cancel' R e
  exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)

/-- The standard window, `L = 2^20`, fits in the randomizer space. -/
theorem window_le : 2 ^ 20 ≤ 2 ^ (8 * N) := Nat.pow_le_pow_right (by norm_num) (by norm_num [N])

/-! ### From a missed window to an event on distinct encodings -/

section Generic

variable {G α β : Type} (mk : G → Hashes Id) (ev : G → α → β) (enc : Bytes → α) (dec : β → Bytes)
  (B : Finset β)

/-- The hash on 120-byte inputs reads `ev g` at the encoding `enc`, through the decoding `dec`. -/
def Reads : Prop := ∀ g x, x.length = 120 → (mk g).keccak256 x = dec (ev g (enc x))

/-- The encoding is injective on 120-byte inputs. -/
def EncInj : Prop := ∀ x y : Bytes, x.length = 120 → y.length = 120 → enc x = enc y → x = y

/-- Every output outside `B` lands. -/
def Covers : Prop := ∀ y, y ∉ B → Lands 10 (dec y)

/-- A missed window: the encodings of its inputs all fall into `B`. -/
theorem exists_window_of_not_windowHit (hread : Reads mk ev enc dec) (hB : Covers dec B)
    {P root : Bytes} (hP : P.length = N) (hroot : root.length = N) {L : ℕ} {g : G}
    (hg : ¬ WindowHit (mk g) P root 10 L) :
    ∃ i : Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N)),
      ∀ x ∈ (windowInputs P root i.1.toList i.2 L).map enc, ev g x ∈ B := by
  rw [windowHit_iff] at hg
  push Not at hg
  obtain ⟨m, hm, R, hR, hk⟩ := hg
  refine ⟨(⟨m.toArray, by simpa using hm⟩, ⟨R, hR⟩), ?_⟩
  show ∀ x ∈ (windowInputs P root m R L).map enc, ev g x ∈ B
  simp only [windowInputs, List.map_map, List.mem_map, List.mem_range, Function.comp]
  rintro _ ⟨k, hk', rfl⟩
  by_contra hy
  have h := hB _ hy
  rw [← hread g _ (length_hmsgInput _ hP hroot hm)] at h
  exact hk k hk' (by simpa using h)

theorem card_messages_starts :
    Fintype.card (Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N))) = 2 ^ 480 := by
  rw [Fintype.card_prod, card_vector_uInt8, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl,
    ← pow_mul, ← pow_add]
  exact congrArg (2 ^ ·) (rfl : 8 * MSG_LEN + 8 * N = 480)

theorem windowEnc_nodup (henc : EncInj enc) {P root m : Bytes} (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) (R : ℕ) {L : ℕ} (hL : L ≤ 2 ^ (8 * N)) :
    ((windowInputs P root m R L).map enc).Nodup := by
  refine (windowInputs_nodup P root m R hL).map_on fun x hx y hy h ↦ ?_
  simp only [windowInputs, List.mem_map] at hx hy
  obtain ⟨k, -, rfl⟩ := hx
  obtain ⟨k', -, rfl⟩ := hy
  exact henc _ _ (length_hmsgInput _ hP hroot hm) (length_hmsgInput _ hP hroot hm) h

variable {mk ev enc dec B}

/-- **Fixed-pair cutoff.** If any `L` distinct encodings all fall into `B` with probability at most
`ρ`, some message and start miss throughout their window with probability at most `2^480 ρ`. -/
theorem prob_not_windowHit_le {m : Type → Type} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (mx : m G) (hread : Reads mk ev enc dec) (henc : EncInj enc)
    (hB : Covers dec B) {L : ℕ} {ρ : ℝ≥0∞}
    (hρ : ∀ xs : List α, xs.Nodup → xs.length = L → Pr{let g ← mx}[∀ x ∈ xs, ev g x ∈ B] ≤ ρ)
    (hL : L ≤ 2 ^ (8 * N)) {P root : Bytes} (hP : P.length = N) (hroot : root.length = N) :
    Pr{let g ← mx}[¬ WindowHit (mk g) P root 10 L] ≤ 2 ^ 480 * ρ := by
  calc Pr{let g ← mx}[¬ WindowHit (mk g) P root 10 L]
      ≤ Pr{let g ← mx}[∃ i : Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N)),
          ∀ x ∈ (windowInputs P root i.1.toList i.2 L).map enc, ev g x ∈ B] :=
        prEvent_mono _ _ _ fun g hg ↦ exists_window_of_not_windowHit mk ev enc dec B hread hB hP
          hroot hg
    _ ≤ Fintype.card (Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N))) * ρ :=
        prEvent_exists_le_card_mul _ _ fun i ↦ hρ _
          (windowEnc_nodup enc henc hP hroot (by simp) _ hL)
          (by rw [List.length_map, length_windowInputs])
    _ = 2 ^ 480 * ρ := by rw [card_messages_starts, Nat.cast_pow, Nat.cast_ofNat]

theorem card_roots_messages_starts :
    Fintype.card (Vector UInt8 N × Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N))) = 2 ^ 640 := by
  rw [Fintype.card_prod, card_messages_starts, card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 from rfl,
    ← pow_mul, ← pow_add]
  exact congrArg (2 ^ ·) (rfl : 8 * N + 480 = 640)

/-- **Root-union cutoff.** Some root of `N` bytes has a missed window with probability at most
`2^640 ρ`: no independence between the root and `g` is needed. -/
theorem prob_exists_root_not_windowHit_le {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (mx : m G) (hread : Reads mk ev enc dec)
    (henc : EncInj enc) (hB : Covers dec B) {L : ℕ} {ρ : ℝ≥0∞}
    (hρ : ∀ xs : List α, xs.Nodup → xs.length = L → Pr{let g ← mx}[∀ x ∈ xs, ev g x ∈ B] ≤ ρ)
    (hL : L ≤ 2 ^ (8 * N)) {P : Bytes} (hP : P.length = N) :
    Pr{let g ← mx}[∃ root : Bytes, root.length = N ∧ ¬ WindowHit (mk g) P root 10 L] ≤
      2 ^ 640 * ρ := by
  calc Pr{let g ← mx}[∃ root : Bytes, root.length = N ∧ ¬ WindowHit (mk g) P root 10 L]
      ≤ Pr{let g ← mx}[∃ i : Vector UInt8 N × Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N)),
          ∀ x ∈ (windowInputs P i.1.toList i.2.1.toList i.2.2 L).map enc, ev g x ∈ B] := by
        refine prEvent_mono _ _ _ fun g ⟨root, hroot, hg⟩ ↦ ?_
        obtain ⟨⟨v, R⟩, h⟩ := exists_window_of_not_windowHit mk ev enc dec B hread hB hP hroot hg
        exact ⟨(⟨root.toArray, by simpa using hroot⟩, v, R), by simpa using h⟩
    _ ≤ Fintype.card (Vector UInt8 N × Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N))) * ρ :=
        prEvent_exists_le_card_mul _ _ fun i ↦ hρ _
          (windowEnc_nodup enc henc hP (by simp) (by simp) _ hL)
          (by rw [List.length_map, length_windowInputs])
    _ = 2 ^ 640 * ρ := by rw [card_roots_messages_starts, Nat.cast_pow, Nat.cast_ofNat]

/-- A root computed from `g` itself is covered by the root union. -/
theorem prob_not_windowHit_rootOf_le {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (mx : m G) (hread : Reads mk ev enc dec)
    (henc : EncInj enc) (hB : Covers dec B) {L : ℕ} {ρ : ℝ≥0∞}
    (hρ : ∀ xs : List α, xs.Nodup → xs.length = L → Pr{let g ← mx}[∀ x ∈ xs, ev g x ∈ B] ≤ ρ)
    (hL : L ≤ 2 ^ (8 * N)) {P : Bytes} (hP : P.length = N) (rootOf : G → Bytes)
    (hroot : ∀ g, (rootOf g).length = N) :
    Pr{let g ← mx}[¬ WindowHit (mk g) P (rootOf g) 10 L] ≤ 2 ^ 640 * ρ :=
  (prEvent_mono _ _ _ fun g hg ↦ ⟨rootOf g, hroot g, hg⟩).trans
    (prob_exists_root_not_windowHit_le mx hread henc hB hρ hL hP)

end Generic

/-! ### Uniform permutations and uniform functions -/

section Uniform

variable {α β : Type} [Fintype α] [DecidableEq α]

/-- Sampling without replacement: for a uniform permutation, `ρ = (|B| / N)^L`. -/
theorem perm_rho [SampleableType (Equiv.Perm α)] (B : Finset α) (L : ℕ) (xs : List α)
    (hxs : xs.Nodup) (hlen : xs.length = L) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ xs, σ x ∈ B] ≤ ((B.card : ℝ≥0∞) / Fintype.card α) ^ L :=
  hlen ▸ Sampling.prob_forall_mem_list_perm_le xs hxs B

/-- For a uniform function, `ρ = (|B| / |β|)^L` exactly. -/
theorem fun_rho [Fintype β] [DecidableEq β] [SampleableType (α → β)] (B : Finset β) (L : ℕ)
    (xs : List α) (hxs : xs.Nodup) (hlen : xs.length = L) :
    Pr{let f ← $ᵗ (α → β)}[∀ x ∈ xs, f x ∈ B] ≤ ((B.card : ℝ≥0∞) / Fintype.card β) ^ L :=
  (hlen ▸ Sampling.prob_forall_mem_list_fun xs hxs B).le

end Uniform

end leanSphincs.Quantum.Windows
