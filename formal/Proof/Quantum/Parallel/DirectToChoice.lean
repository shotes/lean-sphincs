module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Choice.Basic
public import Proof.Quantum.Parallel.Inject

@[expose] public section

/-!
# Classical port vectors as coherently chosen slots

Let `e : C ≃ R false ⊕ R true` be an arbitrary split of a register `C`. A direct layer with a
classical port vector `b : Fin P → Bool` is a coherent-choice layer on `Fin P → C` restricted to
the basis states whose slot `j` lies in the summand `R (b j)`: the basis injection
`coherent e b v j = e.symm (inl (v j))` for `b j = false` and `e.symm (inr (v j))` for
`b j = true` (`slot`). The coherent action preserves each summand and agrees there with the port's
action (`slot_perm`), so it intertwines the two layers (`coherent_act`).

The compiler `toChoice` replaces each direct layer by one coherent layer through this injection
(`Proof.Quantum.Parallel.Inject`), with no dummy wire and no ancillary register. For any family of
actions, the compiled adversary `directToChoice e a` has the same fixed-world law, including the
signing log (`lawOf_directToChoice`), the same `q` and `s` (`bounded_directToChoice`) and the same
sampled winning mass (`sampledWin_directToChoice`). Security of the coherent-choice game therefore
gives security of the direct game with the same bound (`secure_of_choice`), for every width,
including `P = 0`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {Ω : Type} {R : Bool → QReg} {C : QReg} {P : ℕ}

/-- The register family of the coherent-choice layer: one port, whose register is `C`. -/
abbrev choiceFam (C : QReg) : Unit → QReg := fun _ ↦ C

/-- The port vector of a coherent-choice layer. -/
abbrev choicePorts (P : ℕ) : Fin P → Unit := fun _ ↦ ()

/-- A slot of port `b`, as the summand `R b` of `C`. -/
def slot (e : C ≃ R false ⊕ R true) : (b : Bool) → R b → C
  | false, x => e.symm (.inl x)
  | true, x => e.symm (.inr x)

theorem slot_injective (e : C ≃ R false ⊕ R true) (b : Bool) : Function.Injective (slot e b) := by
  cases b <;> intro x y h <;> simpa [slot] using h

/-- The coherent action fixes the summand of each port and acts there as the port. -/
theorem slot_perm (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (b : Bool) (x : R b) :
    Choice.perm e A (slot e b x) = slot e b (A b x) := by
  cases b <;> simp [slot, Choice.perm]

/-- The basis injection of a classical port vector into the coherent slots. -/
def coherent (e : C ≃ R false ⊕ R true) (b : Fin P → Bool) (v : reg P R b) :
    reg P (choiceFam C) (choicePorts P) :=
  fun j ↦ slot e (b j) (v j)

theorem coherent_injective (e : C ≃ R false ⊕ R true) (b : Fin P → Bool) :
    Function.Injective (coherent e b) :=
  fun _ _ h ↦ funext fun j ↦ slot_injective e (b j) (congrFun h j)

/-- **Intertwining**: the coherent layer applies the direct layer on the image. -/
theorem coherent_act (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (b : Fin P → Bool)
    (v : reg P R b) :
    coherent e b (act P A b v) =
      act P (Choice.choiceAct e A) (choicePorts P) (coherent e b v) :=
  funext fun j ↦ (slot_perm e A (b j) (v j)).symm

/-- One coherent-choice layer for each direct layer. -/
noncomputable def toChoice (e : C ≃ R false ⊕ R true) :
    Compiler (reg P R) (reg P (choiceFam C)) 1 where
  blk b := injBlock (choicePorts P) (coherent e b) (coherent_injective e b)
  cost _ := injBlock_cost _ _ _

/-- The coherent-choice adversary that makes each direct layer as one coherent layer. -/
noncomputable def directToChoice (e : C ≃ R false ⊕ R true) (a : Adversary P R) :
    Adversary P (choiceFam C) :=
  (toChoice e).compile a

theorem oracle_toChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) :
    (toChoice (P := P) e).oracle (oracle P (Choice.choiceAct e A)) = oracle P A :=
  (toChoice e).oracle_unitary fun b ↦
    run₂_injBlock _ (choicePorts P) (coherent_injective e b) (coherent_act e A b)

/-- **Fixed-world law**: forgery and chronological signing log. -/
theorem lawOf_directToChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (h : Honest)
    (a : Adversary P R) :
    lawOf (oracle P (Choice.choiceAct e A)) h (directToChoice e a) = lawOf (oracle P A) h a := by
  rw [directToChoice, Compiler.lawOf_compile, oracle_toChoice]

theorem winOf_directToChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (h : Honest)
    (a : Adversary P R) :
    winOf (oracle P (Choice.choiceAct e A)) h (directToChoice e a) = winOf (oracle P A) h a := by
  rw [winOf, winOf, lawOf_directToChoice]

theorem win_directToChoice (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (h : Honest)
    (a : Adversary P R) :
    win (act P (Choice.choiceAct e A)) h (directToChoice e a) = win (act P A) h a :=
  winOf_directToChoice e A h a

/-- One coherent layer per direct layer; the signing requests are unchanged. -/
theorem bounded_directToChoice (e : C ≃ R false ⊕ R true) {a : Adversary P R} {q s : ℕ}
    (ha : Bounded a q s) : Bounded (directToChoice e a) q s := by
  have hb := (toChoice e).bounded ha
  rw [one_mul] at hb
  exact hb

/-- The same equality after sampling the actions and the honest algorithms. -/
theorem sampledWin_directToChoice (e : C ≃ R false ⊕ R true) (μ : Distribution Ω)
    (A : Ω → QuantumGame.Action R) (h : Ω → Honest) (a : Adversary P R) :
    sampledWin μ (fun ω ↦ oracle P (Choice.choiceAct e (A ω))) h (directToChoice e a) =
      sampledWin μ (fun ω ↦ oracle P (A ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_directToChoice e (A ω) (h ω) a)

/-- **Direct from coherent choice.** A bound for coherently chosen slots holds for every
classical port vector, at the same width, depth, signing limit and bound. -/
theorem secure_of_choice (e : C ≃ R false ⊕ R true) {μ : Distribution Ω}
    {A : Ω → QuantumGame.Action R} {h : Ω → Honest} {s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure P (choiceFam C) μ (fun ω ↦ oracle P (Choice.choiceAct e (A ω))) h s bound) :
    Secure P R μ (fun ω ↦ oracle P (A ω)) h s bound :=
  QuantumGame.Secure.of_bounded fun q a ha ↦
    (sampledWin_directToChoice e μ A h a).symm.trans_le
      (QuantumGame.Secure.apply_bounded hs q (directToChoice e a) (bounded_directToChoice e ha))

end leanSphincs.QuantumGame.Parallel
