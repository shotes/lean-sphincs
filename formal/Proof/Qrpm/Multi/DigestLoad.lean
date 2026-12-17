module

public import Proof.Qrpm.Assembly.LoadRoot
public import Proof.Qrpm.Assembly.GraphLabels
public import Proof.Qrpm.Multi.LoadFactorial

@[expose] public section

/-!
# Global rate injection and capacity load 1,024 of the digest labels of all users

The digest labels of `n` users are `GLab n = Fin n × Lab` (`D = n · 2^480` labels). User `i` hashes
label `(m, b)` at the input `hmIn (P i) (root i) (m, b)` (zero capacity), with `P i` its public
word and `root i` its root, both fixed before the transformed coordinates `(π, k, k')` are averaged.

* `gIn_injective`: for distinct public words the inputs of all labels of all users are distinct:
  the one-block `H_msg` inputs carry the public word at bytes `[20, 40)`.
* `DigestLoad1024`: the middle rates of all labels are distinct and at most `G = 1024` labels of
  all users share an `h` cell. It is a condition on the reference coordinates only. A load of
  eighteen is impossible by pigeonhole at `D = 2^520`.
* `avg_not_digestLoad1024_le`: for every `k` it fails for at most `D² / 2^1087 + E_occ(D)` of
  `(π, k')`: rate collisions cost `D² / |X|`; at distinct middle rates the cells are independent
  translates of `k'`, and a load of `1024` (already exceeding `1023`) needs a `1024`-subset of
  labels at one cell, `C(D, 1024) / |Z|^1023 ≤ occCost D` (`LoadFactorial`).
  `avg_not_digestLoad1024_keys_le` over a uniform joint key; `digestCost_le`: at most
  `n (2^-87 + 2^-105)` for `n ≤ 2^40`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak

/-- **The digest labels of all users.** -/
abbrev GLab (n : ℕ) : Type := Fin n × Lab

theorem card_glab_nat (n : ℕ) : Fintype.card (GLab n) = n * 2 ^ 480 := by
  have h : Fintype.card Lab = 2 ^ 480 := by
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [card_lab, Nat.cast_pow, Nat.cast_ofNat]
  rw [Fintype.card_prod, Fintype.card_fin, h]

theorem card_glab (n : ℕ) : (Fintype.card (GLab n) : ℝ≥0∞) = n * 2 ^ 480 := by
  rw [card_glab_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **The permutation input of a global label**: its owner's `H_msg` input. -/
def gIn {n : ℕ} (P root : Fin n → Bytes) (z : GLab n) : X × Z := hmIn (P z.1) (root z.1) z.2

/-- The public word sits at bytes `[20, 40)` of an `H_msg` address. -/
theorem addr_param {P root : Bytes} (hP : P.length = N) (m : Req) (b : Stopped.Base) :
    ((Stopped.addr P root m b).drop 20).take 20 = P := by
  rw [Stopped.addr, Quantum.Windows.hmsgInput, List.append_assoc, List.append_assoc,
    List.append_assoc, List.drop_left' (Stopped.length_be_word _)]
  exact List.take_left' hP

theorem gIn_snd {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (z : GLab n) : (gIn P root z).2 = 0 :=
  hmIn_snd (hP z.1) (hr z.1) z.2

/-- **Distinct users' labels have distinct inputs** when the public words are distinct. -/
theorem gIn_injective {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    Function.Injective (gIn P root) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hl (l : Fin n) (c : Lab) : (Stopped.addr (P l) (root l) c.1 c.2).length < 136 := by
    rw [Stopped.length_addr (hP l) (hr l)]
    norm_num
  have h1 := keccakStateEquiv.injective h
  rw [Quantum.Layout.firstInput_inj] at h1
  have h2 := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) (hl i a) (hl j b) h1).1
  have hij : i = j := by
    refine hinj ?_
    have e := congrArg (fun l : Bytes ↦ (l.drop 20).take 20) h2
    rwa [addr_param (hP i), addr_param (hP j)] at e
  subst hij
  exact Prod.ext rfl (hmIn_injective (hP i) (hr i) h)

/-- Distinct labels of all users have distinct input rates (the `k` cells). -/
theorem gIn_fst_injective {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    Function.Injective fun z ↦ (gIn P root z).1 := fun a b h ↦
  gIn_injective hP hr hinj (Prod.ext h ((gIn_snd hP hr a).trans (gIn_snd hP hr b).symm))

/-- **Global rate injection and capacity load `1024`**: the middle rates of all users' labels are
distinct and at most `1024` labels share an `h` cell. -/
def DigestLoad1024 {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) :
    Prop :=
  Static 1024 k k' π (gIn P root)

/-- **The cost of the global digest load**: `D² 2^-1087 + E_occ(D)` at `D = n 2^480`. -/
noncomputable def digestCost (n : ℕ) : ℝ≥0∞ :=
  ((n * 2 ^ 480 : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + occCost (n * 2 ^ 480)

/-- The generic unordered bound at load `1023` is at most `digestCost n`: the rate term
`D² / 2^1088` weakens to `2^-1087`, the `1024`-subsets pay `occCost D`. -/
theorem digestCost_ge (n : ℕ) :
    (Fintype.card (GLab n) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ((Fintype.card (GLab n)).choose (1023 + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ 1023)⁻¹ ≤
      digestCost n := by
  have hX : (Fintype.card X : ℝ≥0∞) = 2 ^ 1088 := by
    rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]
  have hZ : (Fintype.card Z : ℝ≥0∞) = 2 ^ 512 := by
    rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  rw [hX, hZ, card_glab_nat]
  refine add_le_add ?_ (choose_le_occCost _)
  gcongr
  · exact one_le_two
  · norm_num

/-- **The global digest load fails** for at most `D² / 2^1087 + E_occ(D)` of `(π, k')`, for every
`k`, public words and roots, the words distinct: a load above `1024` exceeds `1023`. -/
theorem avg_not_digestLoad1024_le {n : ℕ} {P root : Fin n → Bytes} (hP : ∀ i, (P i).length = N)
    (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬DigestLoad1024 P root k k' π)) ≤
      digestCost n :=
  (avg_mono fun _ ↦ avg_mono fun _ ↦ flag_mono fun h h' ↦
      h ⟨h'.1, fun z ↦ (h'.2 z).trans (Nat.le_succ _)⟩).trans
    ((avg_not_static_le' (gIn P root) (gIn_injective hP hr hinj) k 1023).trans (digestCost_ge n))

/-- **Over the joint key**, in the order `π, f`. -/
theorem avg_not_digestLoad1024_keys_le {n : ℕ} {P root : Fin n → Bytes}
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : Paths.JointKey ↦
      flag (¬DigestLoad1024 P root (Paths.keys f).1 (Paths.keys f).2 π)) ≤ digestCost n := by
  rw [avg_congr fun π ↦ Paths.avg_keys fun k k' ↦ flag (¬DigestLoad1024 P root k k' π), avg_comm]
  exact avg_le fun k ↦ avg_not_digestLoad1024_le hP hr hinj k

/-- The words of the users as bytes. -/
theorem word_bytes_injective {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A) :
    Function.Injective fun i ↦ (A i).toList :=
  fun _ _ h ↦ hA (Vector.toList_inj.mp h)

/-- **At the users' public words and roots** `rootBytes p (y i)`. -/
theorem avg_not_digestLoad1024_users_le (p : Profile) {n : ℕ} {A : Fin n → Word}
    (hA : Function.Injective A) (y : Fin n → @Paths.Round p.params → X) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : Paths.JointKey ↦
      flag (¬DigestLoad1024 (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i))
        (Paths.keys f).1 (Paths.keys f).2 π)) ≤ digestCost n :=
  avg_not_digestLoad1024_keys_le (fun _ ↦ Vector.length_toList) (fun i ↦ by
    let _ := p.params
    exact (bytesLE_length _ _).trans hashBytes_eq) (word_bytes_injective hA)

/-- **At most `2^40` users**: `digestCost n ≤ n (2^-87 + 2^-105)`. -/
theorem digestCost_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    digestCost n ≤ n * (((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 105)⁻¹) := by
  have h1 : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  have e1 : (2 : ℝ≥0∞) ^ (480 * 2) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ = ((2 : ℝ≥0∞) ^ 127)⁻¹ :=
    two_pow_mul_inv (480 * 2) 127
  have e2 : (2 : ℝ≥0∞) ^ 40 * ((2 : ℝ≥0∞) ^ 127)⁻¹ = ((2 : ℝ≥0∞) ^ 87)⁻¹ :=
    two_pow_mul_inv 40 87
  rw [mul_add, digestCost]
  refine add_le_add ?_ (occCost_le le_rfl hn)
  calc ((n * 2 ^ 480 : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹
      = n * (n * ((2 : ℝ≥0∞) ^ (480 * 2) * ((2 : ℝ≥0∞) ^ 1087)⁻¹)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, sq, mul_assoc,
          mul_assoc]
    _ ≤ n * (2 ^ 40 * ((2 : ℝ≥0∞) ^ 127)⁻¹) := by rw [e1]; gcongr
    _ = n * ((2 : ℝ≥0∞) ^ 87)⁻¹ := by rw [e2]

end leanSphincs.QuantumGame.Multi.Qrpm

end
