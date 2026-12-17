module

public import Proof.Quantum.Compat.MultiRpmSecurity
public import Proof.Qrpm.Parallel.Instances
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Multi.Widen

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {n P : ℕ}

theorem sampledWin_zero_users {I Ω : Type} {R : I → QReg} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest 0)
    (a : Adversary 0 P R) : sampledWin μ O h a = 0 := by
  have empty (w : Ω) : {o | wins (h w) o} = ∅ := Set.eq_empty_of_forall_notMem fun o ↦
    Fin.elim0 o.1.1
  simp only [sampledWin, winOf, empty, MeasureTheory.measure_empty, mul_zero, tsum_zero]

theorem sampledWin_uniform {I Ω : Type} {R : I → QReg} [Fintype Ω] [Nonempty Ω]
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n)
    (a : Adversary n P R) :
    sampledWin (uniform Ω) O h a = avg fun w ↦ winOf (O w) (h w) a := by
  rw [sampledWin, tsum_fintype, avg, Finset.mul_sum]
  rfl

theorem sampledWinWithin_uniform {I Ω : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ} {R : I → QReg}
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n) (q B s : ℕ)
    (a : Adversary n P R) :
    sampledWinWithin (uniform Ω) O h q B s a = avg fun w ↦ winWithin (O w) (h w) q B s a := by
  rw [sampledWinWithin, tsum_fintype, avg, Finset.mul_sum]
  rfl

/-! The uncounted observations below are proof tools only; the security predicates of
`Proof.Quantum.Compat.MultiRpmSecurity` test the counted run. -/

noncomputable def rpmWin (p : Profile) (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  sampledWin (uniform (PermWorld n)) (permutations P) (permHonest p) a

noncomputable def rpmChoiceWin (p : Profile) (a : Adversary n P Parallel.RpmC) : ℝ≥0∞ :=
  sampledWin (uniform (PermWorld n)) (choicePermutations P) (permHonest p) a

/-- Each seed is independent. All key derivations, signatures, the verifier and both
query directions in every lane use the same permutation of the Keccak lanes. -/
noncomputable def permutationWin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (a : Adversary n P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState ↦ avg fun z : Fin n → Seed ↦
    winOf (Parallel.oracle P (rpmAct (e.symm.trans (σ.trans e)))) (fun i ↦ schemeAt p (z i) σ) a

/-- The counted observation: winning within `q` rounds, `B` signing requests and `s` requests
to every user, averaged over the shared permutation and the seed vector. -/
noncomputable def permutationWinWithin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (q B s : ℕ) (a : Adversary n P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState ↦ avg fun z : Fin n → Seed ↦
    winWithin (Parallel.oracle P (rpmAct (e.symm.trans (σ.trans e))))
      (fun i ↦ schemeAt p (z i) σ) q B s a

theorem rpmWin_eq (p : Profile) (a : Adversary n P Parallel.Rpm) :
    rpmWin p a = permutationWin keccakStateEquiv p a := by
  rw [rpmWin, sampledWin_uniform, avg_prod]
  rfl

/-- **Counted expansion.** The public direct observation is the average over the shared
permutation and the seed vector, with the identical action. -/
theorem rpmWinWithin_eq (p : Profile) (q B s : ℕ) (a : Adversary n P Parallel.Rpm) :
    rpmWinWithin p q B s a = permutationWinWithin keccakStateEquiv p q B s a := by
  rw [rpmWinWithin, sampledWinWithin_uniform, avg_prod]
  rfl

/-- The counted direct observation is the uncounted one of the stopped adversary. -/
theorem rpmWinWithin_eq_stop (p : Profile) (q B s : ℕ) (a : Adversary n P Parallel.Rpm) :
    rpmWinWithin p q B s a = rpmWin p (stop q B s a) :=
  sampledWinWithin_eq_stop _ _ _ q B s a

theorem rpmChoiceWinWithin_eq_stop (p : Profile) (q B s : ℕ)
    (a : Adversary n P Parallel.RpmC) :
    rpmChoiceWinWithin p q B s a = rpmChoiceWin p (stop q B s a) :=
  sampledWinWithin_eq_stop _ _ _ q B s a

/-- Coherent direction choice at width `P` from direct rounds of width `2 * P`, with the
same users, depth, signing caps and bound. -/
theorem rpmSecure_widen (p : Profile) {B s : ℕ} {b : ℕ → ℝ≥0∞}
    (h : Secure n (2 * P) Parallel.Rpm (uniform (PermWorld n)) (permutations (2 * P))
      (permHonest p) B s b) :
    Secure n P Parallel.RpmC (uniform (PermWorld n)) (choicePermutations P) (permHonest p) B s b :=
  secure_widen (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
    (A := fun w : PermWorld n ↦ rpmAction w.1)
    (fun w ↦ Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans
      (w.1.trans keccakStateEquiv))) h

/-- A `Secure` bound gives the public direct predicate at each depth. -/
theorem QrpmDirectSecure.of_secure {p : Profile} {B s : ℕ} {f : ℕ → ℝ≥0∞}
    (h : Secure n P Parallel.Rpm (uniform (PermWorld n)) (permutations P) (permHonest p) B s f)
    (q : ℕ) : QrpmDirectSecure p n P q B s (f q) :=
  fun a ↦ h q a

theorem QrpmCoherentSecure.of_secure {p : Profile} {B s : ℕ} {f : ℕ → ℝ≥0∞}
    (h : Secure n P Parallel.RpmC (uniform (PermWorld n)) (choicePermutations P)
      (permHonest p) B s f) (q : ℕ) : QrpmCoherentSecure p n P q B s (f q) :=
  fun a ↦ h q a

end leanSphincs.QuantumGame.Multi
