module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Compile.Basic

@[expose] public section

/-!
# Serializing one parallel layer into scalar calls

A layer of the parallel game calls the port `b j` on each wire `j : Fin P` of the register
`reg P R b`. This file writes that layer as a block of `P` scalar calls on the **same** register.

* `split R b j` moves the wire `j` into the query position (`Equiv.piSplitAt`), and `onWire b j σ`
  permutes the wire `j` alone.
* `wireCall R b j` brings the wire `j` into the query position, calls the port `b j` on it, with the
  other wires in the frame, and restores the original ordering.
* `serialPrefix R b k hk` makes the calls on the wires `0, …, k - 1` in order, on the fixed register
  of all `P` wires: the empty block at `k = 0` and one more `wireCall` at each step. It makes at
  most `k` calls (`isTotalQueryBound_serialPrefix`).
* `compiler P R` is the compiler whose block for a layer `b` is the full prefix `k = P`. Against
  the unitary oracle of any action `A`, it implements exactly the parallel oracle of the
  pointwise action `act P A` (`compiler_oracle_unitary`): the prefix of length `k` permutes the
  first `k` wires by their actions (`run₂_serialPrefix_unitary`, `prefixPerm_apply`).

Width `0` is included: the block is then the empty program.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I : Type} {P : ℕ}

/-! ## Wires -/

section wires

variable (R : I → QReg) (b : Fin P → I)

/-- The wires other than `j`. -/
abbrev others (j : Fin P) : QReg :=
  QReg.of ((k : {k : Fin P // k ≠ j}) → R (b k))

/-- Move the wire `j` into the query position, the other wires behind it. -/
def split (j : Fin P) : reg P R b ≃ R (b j) × others R b j :=
  Equiv.piSplitAt j fun k ↦ R (b k)

variable {R}

/-- Permute the wire `j` alone. -/
def onWire (j : Fin P) (σ : Equiv.Perm (R (b j))) : Equiv.Perm (reg P R b) :=
  ((split R b j).trans (σ.prodCongr (Equiv.refl _))).trans (split R b j).symm

theorem onWire_apply_self (j : Fin P) (σ : Equiv.Perm (R (b j))) (x : reg P R b) :
    onWire b j σ x j = σ (x j) := by
  simp [onWire, split]

theorem onWire_apply_of_ne {j k : Fin P} (h : k ≠ j) (σ : Equiv.Perm (R (b j)))
    (x : reg P R b) : onWire b j σ x k = x k := by
  simp [onWire, split, h]

/-- The first `k` wires, each permuted by the action of its port. -/
def prefixPerm (A : Action R) : (k : ℕ) → k ≤ P → Equiv.Perm (reg P R b)
  | 0, _ => Equiv.refl _
  | k + 1, hk => (prefixPerm A k (Nat.le_of_succ_le hk)).trans (onWire b ⟨k, hk⟩ (A (b ⟨k, hk⟩)))

theorem prefixPerm_apply (A : Action R) (k : ℕ) (hk : k ≤ P) (x : reg P R b) (j : Fin P) :
    prefixPerm b A k hk x j = if (j : ℕ) < k then A (b j) (x j) else x j := by
  induction k with
  | zero => simp [prefixPerm]
  | succ k ih =>
    change onWire b ⟨k, hk⟩ (A (b ⟨k, hk⟩)) (prefixPerm b A k (Nat.le_of_succ_le hk) x) j = _
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      rw [onWire_apply_self, ih]
      simp
    · have hj' : (j : ℕ) ≠ k := fun e ↦ hj (Fin.ext e)
      rw [onWire_apply_of_ne b hj, ih]
      by_cases hlt : (j : ℕ) < k
      · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬(j : ℕ) < k + 1 by omega)]

/-- The prefix of all `P` wires is the pointwise action of the layer. -/
theorem prefixPerm_full (A : Action R) : prefixPerm b A P le_rfl = act P A b :=
  Equiv.ext fun x ↦ funext fun j ↦ by
    rw [prefixPerm_apply, ite_eq_left j.2]
    rfl

end wires

/-! ## Blocks -/

section blocks

variable (R : I → QReg) (b : Fin P → I)

/-- Call the port `b j` on the wire `j`, with the other wires in the frame, and restore the
original ordering of the wires. -/
noncomputable def wireCall (j : Fin P) : Block R (reg P R b) :=
  (QuantumComp₂.query (spec := directSpec R) (b j) (others R b j) (split R b j)).bind fun _ ↦
    QComp.act (SubInstrument.relabel (split R b j).symm)

/-- The calls on the wires `0, …, k - 1`, in order, on the register of all `P` wires. -/
noncomputable def serialPrefix : (k : ℕ) → k ≤ P → Block R (reg P R b)
  | 0, _ => QuantumComp₂.pure ()
  | k + 1, hk => (serialPrefix k (Nat.le_of_succ_le hk)).bind fun _ ↦ wireCall R b ⟨k, hk⟩

theorem serialPrefix_zero (hk : 0 ≤ P) : serialPrefix R b 0 hk = QuantumComp₂.pure () :=
  rfl

theorem serialPrefix_succ (k : ℕ) (hk : k + 1 ≤ P) :
    serialPrefix R b (k + 1) hk =
      (serialPrefix R b k (Nat.le_of_succ_le hk)).bind fun _ ↦ wireCall R b ⟨k, hk⟩ :=
  rfl

theorem isTotalQueryBound_wireCall (j : Fin P) :
    QuantumComp.IsTotalQueryBound (wireCall R b j) 1 :=
  ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩

theorem isTotalQueryBound_serialPrefix (k : ℕ) (hk : k ≤ P) :
    QuantumComp.IsTotalQueryBound (serialPrefix R b k hk) k := by
  induction k with
  | zero => exact IFreeM.isChargeBound_pure _ _
  | succ k ih =>
    exact FreeM₂.isChargeBound_bind (ih (Nat.le_of_succ_le hk))
      fun _ ↦ isTotalQueryBound_wireCall R b ⟨k, hk⟩

/-- The run of one wire call against any runtime: the call on the wire, then the relabelling that
restores the ordering. -/
theorem run₂_wireCall (O : QuantumRuntime (directSpec R)) (j : Fin P) :
    O.run₂ .instruments (wireCall R b j) =
      (O.queryStep (b j) (others R b j) (split R b j)).bind fun _ ↦
        (SubInstrument.relabel (split R b j).symm).frame O.D := by
  rw [wireCall, QuantumRuntime.run₂_query_bind]
  simp only [QuantumRuntime.run₂_act, SubInstrument.bind_pure]

theorem run₂_serialPrefix_succ (O : QuantumRuntime (directSpec R)) (k : ℕ) (hk : k + 1 ≤ P) :
    O.run₂ .instruments (serialPrefix R b (k + 1) hk) =
      (O.run₂ .instruments (serialPrefix R b k (Nat.le_of_succ_le hk))).bind fun _ ↦
        O.run₂ .instruments (wireCall R b ⟨k, hk⟩) :=
  QuantumRuntime.run₂_bind _ _ _ _

variable {R}

/-- Against a runtime whose steps are framed relabellings, a wire call permutes its wire by the
permutation of its port. -/
theorem run₂_wireCall_relabel (O : QuantumRuntime (directSpec R)) (A : Action R)
    (hO : ∀ i, O.step i = (SubInstrument.relabel (A i)).frame O.D) (j : Fin P) :
    O.run₂ .instruments (wireCall R b j) =
      (SubInstrument.relabel (onWire b j (A (b j)))).frame O.D := by
  rw [run₂_wireCall, QuantumRuntime.queryStep, hO]
  simp only [SubInstrument.frame_relabel, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    SubInstrument.relabel_bind_relabel]
  exact congrArg SubInstrument.relabel (Equiv.ext fun _ ↦ rfl)

/-- Against a runtime whose steps are framed relabellings, the prefix of length `k` permutes the
first `k` wires. -/
theorem run₂_serialPrefix_relabel (O : QuantumRuntime (directSpec R)) (A : Action R)
    (hO : ∀ i, O.step i = (SubInstrument.relabel (A i)).frame O.D) (k : ℕ) (hk : k ≤ P) :
    O.run₂ .instruments (serialPrefix R b k hk) =
      (SubInstrument.relabel (prefixPerm b A k hk)).frame O.D := by
  induction k with
  | zero =>
    change _ = (SubInstrument.relabel (Equiv.refl _)).frame O.D
    rw [SubInstrument.relabel_refl, SubInstrument.frame_pure]
    exact QuantumRuntime.run₂_pure _ _ _
  | succ k ih =>
    rw [run₂_serialPrefix_succ, ih, run₂_wireCall_relabel b O A hO, ← SubInstrument.frame_bind,
      SubInstrument.relabel_bind_relabel]
    rfl

/-- Against a unitary oracle, the prefix of length `k` permutes the first `k` wires. -/
theorem run₂_serialPrefix_unitary (A : Action R) (k : ℕ) (hk : k ≤ P) :
    (unitaryOracle A).run₂ .instruments (serialPrefix R b k hk) =
      (SubInstrument.relabel (prefixPerm b A k hk)).frame (unitaryOracle A).D :=
  run₂_serialPrefix_relabel b _ A (fun _ ↦ rfl) k hk

end blocks

/-! ## The compiler of a layer -/

/-- Each layer `b` becomes the calls on its `P` wires, in order. -/
noncomputable def compiler (P : ℕ) (R : I → QReg) : Compiler (reg P R) R P where
  blk b := serialPrefix R b P le_rfl
  cost b := isTotalQueryBound_serialPrefix R b P le_rfl

variable {R : I → QReg}

theorem compiler_blk (b : Fin P → I) : (compiler P R).blk b = serialPrefix R b P le_rfl :=
  rfl

/-- The oracle that the serialized layers implement against a runtime: each layer runs its `P`
calls against it. -/
theorem compiler_oracle_step (O : QuantumRuntime (directSpec R)) (b : Fin P → I) :
    ((compiler P R).oracle O).step b = O.run₂ .instruments (serialPrefix R b P le_rfl) :=
  rfl

/-- **Exact serialization.** Against the unitary oracle of `A`, the serialized layers implement the
parallel oracle of the pointwise action. -/
theorem compiler_oracle_unitary (A : Action R) :
    (compiler P R).oracle (unitaryOracle A) = unitaryOracle (act P A) :=
  (compiler P R).oracle_unitary fun b ↦ by
    rw [compiler_blk, run₂_serialPrefix_unitary, prefixPerm_full]
    rfl

end leanSphincs.QuantumGame.Parallel
