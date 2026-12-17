module

public import Proof.Quantum.Width.Block
public import Proof.Quantum.Compat.Security

@[expose] public section

/-!
# Coherent choice of port from two direct calls

A coherent-choice adversary calls one port on a register `C` whose basis is split by an arbitrary
bijection `e : C ≃ R false ⊕ R true` (`choiceAct`): on the summand `R b` the call applies the
action of port `b` (`perm`). The choice bit is never measured, and the two summands may have
different widths, as for the QROM digest and expansion ports.

One such call is simulated by two direct calls (`block`). For each port, the routed call
`Width.block` sends the selected summand to the port register and otherwise puts there a dummy
vector fixed by the port's action (`Dummies`); the port is called, and the routing is undone,
returning the workspace without discarding or measuring it. The first round
applies the action on `R false` and fixes `R true`; the second does the converse; together they
apply `perm e act` as an exact channel equality on arbitrary entangled inputs (`run₂_block`).

The game-level statements, through the compiler of `Proof.Quantum.Compile.Basic`, are
`law_compile`, `win_compile` and `bounded_compile`: `q` coherent calls become `2 q` direct calls
with the same output law, signing requests unchanged.
-/

open Quantum
open scoped ENNReal

namespace leanSphincs.QuantumGame.Choice

variable {R : Bool → QReg} {C : QReg}

/-- A unit vector on each port register, used in place of the unselected port's input. -/
structure Dummies (R : Bool → QReg) where
  d : ∀ b, R b → ℂ
  norm : ∀ b, ∑ t, star (d b t) * d b t = 1

/-- The action of each port fixes its dummy vector. -/
def Dummies.Fixed (D : Dummies R) (act : Action R) : Prop :=
  ∀ b t, D.d b (act b t) = D.d b t

/-- Two routed direct calls, port `false` on the summand `R false` and then port `true` on the
summand `R true`, simulating one coherent-choice call. -/
noncomputable def block (e : C ≃ R false ⊕ R true) (D : Dummies R) : Block R C :=
  (Width.block false e e.injective (D.d false) (D.norm false) (Equiv.refl _)).bind fun _ ↦
    Width.block true (e.trans (Equiv.sumComm _ _)) (e.trans _).injective (D.d true)
      (D.norm true) (Equiv.refl _)

/-- A simulated coherent-choice call makes two direct calls. -/
theorem block_cost (e : C ≃ R false ⊕ R true) (D : Dummies R) :
    (block e D).IsTotalQueryBound 2 := by
  refine QuantumComp.IsTotalQueryBound.bind (n := 1) (m := 1)
    (Width.block_cost false e e.injective (D.d false) (D.norm false) (Equiv.refl _))
    fun _ p ↦ ?_
  obtain ⟨rfl, _⟩ := p
  exact Width.block_cost ..

/-- **Channel equality.** Against `unitaryOracle act`, the simulation of one call is exactly the
coherent-choice action framed by the runtime register, for every (possibly entangled) input. -/
theorem run₂_block (e : C ≃ R false ⊕ R true) (D : Dummies R) {act : Action R}
    (hD : D.Fixed act) :
    (unitaryOracle act).run₂ .instruments (block e D) =
      (SubInstrument.relabel (perm e act)).frame Unit := by
  rw [block, QuantumRuntime.run₂_bind,
    Width.run₂_block act false e e.injective (D.d false) (D.norm false) (Equiv.refl _)
      ((e.trans (Equiv.sumCongr (act false) (Equiv.refl _))).trans e.symm) (hD false)
      (fun s ↦ by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply]),
    Width.run₂_block act true _ _ (D.d true) (D.norm true) (Equiv.refl _)
      ((e.trans (Equiv.sumCongr (Equiv.refl _) (act true))).trans e.symm) (hD true)
      (fun s ↦ by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply]
        cases e s <;> rfl)]
  refine (SubInstrument.frame_bind Unit _ _).symm.trans ?_
  rw [SubInstrument.relabel_bind_relabel]
  congr 2
  ext s
  simp only [perm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply]
  cases e s <;> rfl

/-- The compiler replacing each coherent-choice call by `block`. -/
noncomputable def compiler (e : C ≃ R false ⊕ R true) (D : Dummies R) :
    Compiler (fun _ : Unit ↦ C) R 2 where
  blk _ := block e D
  cost _ := block_cost e D

/-- The compiled direct oracle is the coherent-choice oracle. -/
theorem oracle_compiler (e : C ≃ R false ⊕ R true) (D : Dummies R) {act : Action R}
    (hD : D.Fixed act) :
    (compiler e D).oracle (unitaryOracle act) = unitaryOracle (choiceAct e act) :=
  (compiler e D).oracle_unitary fun _ ↦ run₂_block e D hD

/-- **Exact coherent-choice reduction.** Against the direct ports, the compiled adversary has the
same output law (forgery and signing log) as the coherent-choice adversary against
`choiceAct e act`. -/
theorem law_compile (e : C ≃ R false ⊕ R true) (D : Dummies R) {act : Action R}
    (hD : D.Fixed act) (h : Honest) (a : Adversary (fun _ : Unit ↦ C)) :
    law act h ((compiler e D).compile a) = law (choiceAct e act) h a := by
  change lawOf _ h _ = lawOf _ h a
  rw [Compiler.lawOf_compile, oracle_compiler e D hD]

/-- The winning masses agree as well. -/
theorem win_compile (e : C ≃ R false ⊕ R true) (D : Dummies R) {act : Action R}
    (hD : D.Fixed act) (h : Honest) (a : Adversary (fun _ : Unit ↦ C)) :
    win act h ((compiler e D).compile a) = win (choiceAct e act) h a := by
  change law act h _ {o | wins h o} = law (choiceAct e act) h a {o | wins h o}
  rw [law_compile e D hD]

/-- `q` coherent-choice calls become `2 q` direct calls; signing requests are unchanged. -/
theorem bounded_compile (e : C ≃ R false ⊕ R true) (D : Dummies R)
    {a : Adversary (fun _ : Unit ↦ C)} {q s : ℕ} (h : Bounded a q s) :
    Bounded ((compiler e D).compile a) (2 * q) s :=
  (compiler e D).bounded h

/-- **Security transfer.** Security against sampled direct actions with `2 q` direct calls gives
security against the coherent-choice game with `q` calls and the same signing limit, provided
every sampled action fixes the dummies. -/
theorem secure_choice (e : C ≃ R false ⊕ R true) (D : Dummies R) {Ω : Type}
    {μ : Distribution Ω} {act : Ω → Action R} (hD : ∀ ω, D.Fixed (act ω)) {h : Ω → Honest}
    {limit : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure μ (fun ω ↦ unitaryOracle (act ω)) h limit bound) :
    Secure μ (fun ω ↦ unitaryOracle (choiceAct e (act ω))) h limit fun q ↦ bound (2 * q) :=
  (compiler e D).secure_of_compile hs fun ω ↦ oracle_compiler e D (hD ω)

end leanSphincs.QuantumGame.Choice
