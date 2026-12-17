module

public import Proof.Quantum.Stopped.Bytes

@[expose] public section

namespace leanSphincs.QuantumGame.Surrogates

open Spec Private Stopped _root_.Quantum
open scoped ENNReal

/-- The public suffix comes from just one detached expansion stream, not
from the public permutation or secret randomizer key. -/
def slot : Slot := slotOf (adrs 2 0 SURROGATE) (adrs_length ..) (adrs_ne_keys (by decide))

def nodes (p : Profile) (T : Table) : List Bytes :=
  if p.b < 20 then chunks ((T slot).toList.take ((20 - p.b) * N)) N else []

theorem sized_nodes (p : Profile) (T : Table) :
    (nodes p T).length = 20 - p.b ∧ ∀ x ∈ nodes p T, x.length = N := by
  unfold nodes
  split
  · have h : ((T slot).toList.take ((20 - p.b) * N)).length = (20 - p.b) * N := by
      rw [List.length_take, Vector.length_toList, min_eq_left]
      cases p <;> decide
    exact ⟨chunks_length _ _ (by decide) _ h, chunks_mem_length _ _ (by decide) _ h⟩
  · simp_all [Nat.sub_eq_zero_of_le]

theorem ten (T : Table) : (nodes .standard T).length = 10 := (sized_nodes .standard T).1

theorem empty (T : Table) : nodes .automated T = [] := by
  rw [nodes, ite_eq_right (by decide)]

theorem length_flatten (p : Profile) (T : Table) :
    (nodes p T).flatten.length = (20 - p.b) * N := by
  have h : ∀ xs : List Bytes, (∀ x ∈ xs, x.length = N) → xs.flatten.length = xs.length * N := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hx
      rw [List.flatten_cons, List.length_append, hx _ List.mem_cons_self,
        ih (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul, add_comm]
  rw [h _ (sized_nodes p T).2, (sized_nodes p T).1]

theorem keygen_nodes (p : Profile) (H : Hash) (P : Word) (T : Table) (R : Bases) :
    (Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b).run.2.surrogates =
      nodes p T := by
  rw [keygen_run (hashes (withBases H R) P zeros T) zeros.toList p.b
    (expansion_keys P zeros T p zeros)]
  simp only [List.take_left' (show P.toList.length = N from Vector.length_toList), nodes]
  split
  · change chunks (expansion P zeros T (P.toList ++ adrs 2 0 SURROGATE ++ zeros.toList)
      ((20 - p.b) * N)) N = _
    have hs : slotInput P zeros slot = P.toList ++ adrs 2 0 SURROGATE ++ zeros.toList :=
      slotInput_slotOf P zeros (adrs_length ..) (adrs_ne_keys (by decide))
    rw [← hs, expansion_slot P zeros T zeros slot (by cases p <;> decide)]
  · rfl

private theorem layer_suffix (K : Hashes Id) (sk : SecretKey) (i : ℕ) (M : Bytes)
    {s r : Bytes} (h : (Gen.signLayer K sk i 2 M).run = some (s, r)) :
    ∃ x : Bytes, s = x ++ sk.surrogates.flatten := by
  unfold Gen.signLayer at h
  generalize Gen.wotsSign K sk.P sk.S 2 = w at h
  simp only [Id.run_bind] at h
  cases hw : (w (position i 2).1 (position i 2).2 M).run with
  | none => simp [hw] at h
  | some sig =>
    simp only [hw, show ¬ 2 < 2 by decide, ↓reduceIte, Id.run_pure, Option.some.injEq,
      Prod.mk.injEq] at h
    exact ⟨_, h.1.symm⟩

private theorem cont_suffix (K : Hashes Id) (sk : SecretKey) (z : Bytes × ℕ × List ℕ)
    {s : Bytes} (h : cont K sk z = some s) : ∃ x : Bytes, s = x ++ sk.surrogates.flatten := by
  obtain ⟨R, i, idx⟩ := z
  unfold cont at h
  generalize Gen.forsSign K sk.P sk.S = f at h
  generalize he : Gen.signLayer K sk = l at h
  simp only [Id.run_bind] at h
  split at h <;> try contradiction
  rw [Id.run_bind] at h
  split at h <;> try contradiction
  rw [Id.run_bind] at h
  split at h <;> try contradiction
  rename_i s₂ r₂ hl
  rw [← he] at hl
  obtain ⟨x, hx⟩ := layer_suffix K sk i _ hl
  rw [Id.run_pure, Option.some.injEq, hx, ← List.append_assoc] at h
  exact ⟨_, h.symm⟩

private theorem sign_suffix (K : Hashes Id) (sk : SecretKey) (m : Req) {s : Bytes}
    (h : (Gen.sign K sk m.toList).run = some s) : ∃ x : Bytes, s = x ++ sk.surrogates.flatten := by
  rw [sign_run K sk (m := m.toList) Vector.length_toList] at h
  generalize (Gen.randomizer K sk m.toList ATTEMPTS
    (toNat ((K.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m.toList)).run.take N))).run = r at h
  cases r with
  | none => contradiction
  | some z =>
    rw [Option.bind] at h
    exact cont_suffix K sk z (s := s) h

/-- This is an exact suffix of *every* successful response, including the first.
No success hypothesis is needed to grant the suffix at time zero. -/
theorem disclosed (p : Profile) (H : Hash) (P : Word) (T : Table) (R : Bases) (m : Req)
    {sig : Bytes} (h : (detached p H P T R).sign m = some sig) :
    ∃ x : Bytes, sig = x ++ (nodes p T).flatten := by
  rw [← keygen_nodes p H P T R]
  unfold detached middle at h
  generalize hashes (withBases H R) P zeros T = K at h ⊢
  simp only [honest] at h
  generalize (Gen.keygen K zeros.toList p.b).run = pair at h ⊢
  exact sign_suffix K pair.2 m (s := sig) h

/-- Only the adversary input changes. In particular the verifier is not given
an extended byte-level key, and the set of fresh pairs is unchanged. -/
def reveal (p : Profile) (T : Table) (h : Honest) : Honest :=
  { h with pk := h.pk ++ (nodes p T).flatten }

variable {I : Type} {Rg : I → QReg}

def forget (p : Profile) (a : Adversary Rg) : Adversary Rg :=
  fun pk ↦ a (pk.take (pk.length - (20 - p.b) * N))

theorem bounded_forget (p : Profile) {a : Adversary Rg} {q s : ℕ} (h : Bounded a q s) :
    Bounded (forget p a) q s := fun _ ↦ h _

theorem project (p : Profile) (T : Table) (h : Honest) (O : QuantumRuntime (directSpec Rg))
    (a : Adversary Rg) :
    winOf O (reveal p T h) (forget p a) = winOf O h a := by
  have hk : forget p a (reveal p T h).pk = a h.pk := by
    simp only [forget, reveal, List.length_append, length_flatten, Nat.add_sub_cancel,
      List.take_left]
  unfold winOf lawOf
  rw [hk]
  rfl

end leanSphincs.QuantumGame.Surrogates
