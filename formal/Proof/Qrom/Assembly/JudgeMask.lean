module

public import Proof.Qrom.Assembly.JudgeRead

@[expose] public section

/-!
# The run of a compiled classical program in the decompressed basis

On a matrix unit `|s⟩⟨s'|` of the decompressed basis (beside any operator of the workspace), the
run of a compiled classical program of reads of `h` that keep the memory is a mask: the branch
`b` keeps the unit exactly when the program returns `b` from `s` and the paths of reads (cells,
values and memories) from `s` and `s'` agree.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Stopped
open Qrpm.Core (Prog compile)
open scoped Kronecker

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}
  [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

/-- A matrix unit of the decompressed basis, written in the compressed basis. -/
noncomputable def pt (s s' : HwReg X Z M) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  compressReg X Z M * Matrix.single s s' 1 * compressReg X Z M

theorem diagonal_single_diagonal {n : Type} [Fintype n] [DecidableEq n] (f : n → ℂ) (s s' : n) :
    diagonal f * Matrix.single s s' 1 * diagonal f = (f s * f s') • Matrix.single s s' 1 := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, Matrix.single_apply]
  by_cases hi : s = i <;> by_cases hj : s' = j <;> simp [hi, hj, mul_comm]

/-- **A memory-keeping read on a decompressed matrix unit**: kept exactly when both sides have the
outcome's memory and read value. -/
theorem conj_readKrausH_pt (z : Z) (upd : M → Option X → M) (hk : ∀ m o, upd m o = m)
    (r : Option X × M) {B : Type} [Fintype B] [DecidableEq B] (Y : Matrix B B ℂ)
    (s s' : HwReg X Z M) :
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ readKrausH z upd r) (Y ⊗ₖ pt s s') =
      if (s.2.2 = r.2 ∧ rv z s = r.1) ∧ (s'.2.2 = r.2 ∧ rv z s' = r.1) then Y ⊗ₖ pt s s'
      else 0 := by
  set C := compressReg X Z M with hC
  set f : HwReg X Z M → ℂ := fun s ↦ if s.2.2 = r.2 ∧ rv z s = r.1 then 1 else 0 with hf
  set K := readKrausH z upd r
  have hd : C * K * C = diagonal f := compress_readKrausH z upd hk r
  have hCC : C * C = 1 := compressReg_mul_self
  have hCH : Cᴴ = C := conjTranspose_compressReg
  have hKC : K * C = C * diagonal f := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
  have hfH : (diagonal f)ᴴ = diagonal f := by
    rw [diagonal_conjTranspose]
    congr 1
    funext s
    simp only [hf, Pi.star_apply]
    split_ifs <;> simp
  have hkey : K * pt s s' * Kᴴ = C * (diagonal f * Matrix.single s s' 1 * diagonal f) * C := by
    have h2 : C * Kᴴ = diagonal f * C := by
      rw [← hCH, ← conjTranspose_mul, hKC, conjTranspose_mul, hfH, hCH]
    rw [pt, ← hC, show K * (C * Matrix.single s s' 1 * C) * Kᴴ =
      (K * C) * Matrix.single s s' 1 * (C * Kᴴ) by simp only [Matrix.mul_assoc], hKC, h2]
    simp only [Matrix.mul_assoc]
  rw [MatrixMap.conj_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hkey, diagonal_single_diagonal]
  simp only [hf]
  split_ifs with h1 h2 h3 <;>
    simp_all [pt]

section run

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {good : LazyProg X Z S D → Prop}
  (v : (s : S) → D s) (m₀ : Finset S × M) (B : QReg)

/-- A classical call of `h` at the cell `adr q`, keeping the memory; a missing value reads as
`0`. -/
noncomputable def rcall {Q : Type} (adr : Q → Z) (q : Q) : QComp (hwReadSpec X Z M) B B X :=
  (readCall (.readH (adr q) (keepUpd (adr q))) B).map fun r ↦ r.1.getD 0

theorem branch_readH_pt (z : Z) (a : Option X × M) (Y : Matrix B B ℂ)
    (s s' : HwReg X Z (Finset S × M)) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
        (realizeT v (readLiftQ good (readCall (.readH z (keepUpd z)) B)))).branch a
          (Y ⊗ₖ pt s s') =
      if a = (rv z s, s.2.2.2) ∧ (rv z s' = rv z s ∧ s'.2.2 = s.2.2) then Y ⊗ₖ pt s s'
      else 0 := by
  refine (branch_readH v m₀ B z (keepUpd z) a _).trans ?_
  have hr : ∀ r : Option X × (Finset S × M), (if (r.1, r.2.2) = a then
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ readKrausH z (fun m o ↦ (m.1, keepUpd z m.2 o)) r)
        (Y ⊗ₖ pt s s') else 0) = if (r.1, r.2.2) = a then
      (if (s.2.2 = r.2 ∧ rv z s = r.1) ∧ (s'.2.2 = r.2 ∧ rv z s' = r.1) then Y ⊗ₖ pt s s'
        else 0) else 0 := fun r ↦ by
    rw [conj_readKrausH_pt z (fun m o ↦ (m.1, keepUpd z m.2 o)) (fun _ _ ↦ rfl)]
  erw [tsum_congr hr]
  rw [tsum_eq_single (rv z s, s.2.2) fun r hr ↦ by
    split_ifs with h1 h2
    · exact absurd (Prod.ext h2.1.2.symm h2.1.1.symm) hr
    · rfl
    · rfl]
  by_cases h : a = (rv z s, s.2.2.2)
  · subst h
    by_cases h' : rv z s' = rv z s ∧ s'.2.2 = s.2.2
    · simp [h'.1, h'.2]
    · have h'' : ¬ (s'.2.2 = s.2.2 ∧ rv z s' = rv z s) := fun h2 ↦ h' ⟨h2.2, h2.1⟩
      simp only [h', h'', and_true, and_false, ite_true, ite_false]
      rfl
  · have h'' : ¬ (rv z s, s.2.2.2) = a := fun h2 ↦ h h2.symm
    simp only [h, h'', false_and, ite_false]
    rfl

theorem realize_pure {α : Type} (a : α) :
    realizeT v (readLiftQ good (QuantumComp₂.pure a : QComp (hwReadSpec X Z M) B B α)) =
      QuantumComp₂.pure a :=
  rfl

/-- **One classical call on a decompressed matrix unit**: kept with the value read at `s` exactly
when `s'` has the same read value and memory. -/
theorem branch_rcall_pt {Q : Type} (adr : Q → Z) (q : Q) (x' : X) (Y : Matrix B B ℂ)
    (s s' : HwReg X Z (Finset S × M)) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
        (realizeT v (readLiftQ good (rcall B adr q)))).branch x' (Y ⊗ₖ pt s s') =
      if (rv (adr q) s' = rv (adr q) s ∧ s'.2.2 = s.2.2) ∧ x' = (rv (adr q) s).getD 0 then
        Y ⊗ₖ pt s s'
      else 0 := by
  rw [rcall, QuantumComp₂.map_eq_bind_pure]
  erw [readLift_bind₂, realizeT_bind₂, run₂_bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (rv (adr q) s, s.2.2.2) fun a ha ↦ by
    erw [branch_readH_pt v m₀ B (adr q) a Y s s']
    rw [ite_eq_right_iff.2 fun h ↦ absurd h.1 ha]
    exact map_zero _]
  erw [branch_readH_pt v m₀ B (adr q) _ Y s s', realize_pure, run₂_pure, branch_pure_eq_ite]
  by_cases hc : rv (adr q) s' = rv (adr q) s ∧ s'.2.2 = s.2.2
  · by_cases hx : x' = (rv (adr q) s).getD 0
    · simp only [hc, hx, and_self, ite_true]
      rfl
    · simp only [hc, hx, and_self, ite_true, and_false, ite_false]
      rfl
  · simp only [hc, and_false, false_and, ite_false]
    split_ifs <;> rfl

/-- Answers read from a decompressed register. -/
def φ {M' Q : Type} (adr : Q → Z) (s : HwReg X Z M') : Q → X := fun q ↦ (rv (adr q) s).getD 0

/-- The path of reads of a classical program from a decompressed register: cells, read values,
memories. -/
def pth {M' Q α : Type} (adr : Q → Z) : Prog Q X α → HwReg X Z M' → List (Z × Option X × M')
  | .pure _, _ => []
  | .call q k, s => (adr q, rv (adr q) s, s.2.2) :: pth adr (k ((rv (adr q) s).getD 0)) s

/-- **The mask of a compiled program on decompressed matrix units.** -/
theorem branch_prog_pt {Q α : Type} [DecidableEq α] (adr : Q → Z) (x : Prog Q X α) (b : α)
    (Y : Matrix B B ℂ) (s s' : HwReg X Z (Finset S × M)) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
        (realizeT v (readLiftQ good (compile (rcall B adr) x)))).branch b (Y ⊗ₖ pt s s') =
      if x.eval (φ adr s) = b ∧ pth adr x s = pth adr x s' then Y ⊗ₖ pt s s' else 0 := by
  induction x with
  | pure a =>
    erw [realize_pure, run₂_pure, branch_pure_eq_ite]
    by_cases h : b = a
    · subst h
      simp [pth, Prog.eval]
      rfl
    · simp only [h, ite_false, LinearMap.zero_apply, pth, Prog.eval, and_true]
      rw [ite_eq_right_iff.2 fun h' ↦ absurd h'.symm h]
      rfl
  | call q k ih =>
    erw [readLift_bind₂, realizeT_bind₂, run₂_bind, DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single (φ adr s q) fun x' hx ↦ by
      erw [branch_rcall_pt v m₀ B adr q x' Y s s']
      rw [ite_eq_right_iff.2 fun h ↦ absurd h.2 hx]
      exact map_zero _]
    erw [branch_rcall_pt v m₀ B adr q _ Y s s']
    by_cases hc : rv (adr q) s' = rv (adr q) s ∧ s'.2.2 = s.2.2
    · simp only [hc, and_self, φ, ite_true]
      erw [ih]
      simp only [pth, Prog.eval, φ, hc, List.cons.injEq, true_and]
      split_ifs <;> rfl
    · simp only [hc, false_and, ite_false]
      rw [ite_eq_right_iff.2 fun h ↦ ?_]
      · exact map_zero _
      · simp only [pth, List.cons.injEq, Prod.mk.injEq] at h
        exact absurd ⟨h.2.1.2.1.symm, h.2.1.2.2.symm⟩ hc

end run

/-- The judge's call is the classical keep-read of `h` at the address of the input. -/
theorem hcall_eq_rcall {M' : Type} [Fintype M'] [DecidableEq M'] (B : QReg) :
    ∃ adr, hcall (M := M') B = rcall (M := M') B adr :=
  ⟨_, rfl⟩

end leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead
