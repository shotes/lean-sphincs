module

public import Proof.Qrpm.Assembly.JudgePaidBook

@[expose] public section

/-!
# The terminal judge credit against a short terminal event

The terminal event of the parallel book is a family `B h d` of registers, indexed by the book's
history `h` and the disclosure `d`. `Terminal B ε N` collects what the judge's held reads need of it:
monotone in `d`, upward closed slices and the fresh bound `ε d` below `N + 1` entries.

* `freshBound_rate_mono`: a fresh bound holds at every larger rate, so a port bound
  `u + price d + 224 c(T)` instantiates the common rate `u + price d + 2⁻¹⁶⁸`.
* `paid_le_terminal`: the judge's leaves held against `B h d ∪ contactJ` pay at most
  `reserve (mass (B h d) ρ) (6 ε d · wt ρ) (wt ρ) 2¹² 2⁻⁴²`, from grade at most `t`,
  `t + 3 · 920 ≤ N`.
* `reserve_zero_eq`: at entry, with no terminal mass, the reserve is `(k √r + e) √w`; with the
  verify credit `k = 4096`, `r = 6 (u + c + 2⁻¹⁶⁸)` and `e = 2⁻⁴² + s 2⁻⁶⁰` the scalar entry bound
  makes it at most `2⁻³³ √w`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning Judge Qrom.Assembly.JudgeLeaf
open scoped Classical ENNReal Kronecker

/-- **A fresh bound holds at every larger rate.** -/
theorem freshBound_rate_mono {S : Set (Dbs X Z)} [DecidablePred (· ∈ S)] {t : ℕ} {ε ε' : ℝ≥0∞}
    (h : FreshBound S t ε) (hε : ε ≤ ε') : FreshBound S t ε' where
  h D hD h₁ h₂ h₃ z hz := (h.h D hD h₁ h₂ h₃ z hz).trans hε
  k D hD h₁ h₂ h₃ x hx := (h.k D hD h₁ h₂ h₃ x hx).trans hε
  k' D hD h₁ h₂ h₃ x hx := (h.k' D hD h₁ h₂ h₃ x hx).trans hε

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (m₀ : M)

/-- **A terminal event family** for the judge's held reads, below `N + 1` database entries. -/
structure Terminal {H : Type}
    (B : H → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (ε : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) (N : ℕ) : Prop where
  mono : ∀ h {d d' : Multiset (@Security.ForsPrice.View p.params)}, d ≤ d' → B h d ⊆ B h d'
  up : ∀ h d W m, UpClosed (slice (B h d) W m)
  fin : ∀ d, ε d ≠ ⊤
  fresh : ∀ h d W m, FreshBound (slice (B h d) W m) (N + 1) (ε d)

omit [Fintype M] [DecidableEq M] in
/-- A terminal family stays terminal at every larger rate and every smaller ceiling. -/
theorem Terminal.weaken {H : Type}
    {B : H → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M)}
    {ε ε' : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞} {N N' : ℕ}
    (hB : Terminal p B ε N) (hε : ∀ d, ε d ≤ ε' d) (hε' : ∀ d, ε' d ≠ ⊤) (hN : N' ≤ N) :
    Terminal p B ε' N' where
  mono := hB.mono
  up := hB.up
  fin := hε'
  fresh h d W m := freshBound_rate_mono ((hB.fresh h d W m).mono (Nat.succ_le_succ hN)) (hε d)

/-- **The judge's paid part against a terminal event.** -/
theorem paid_le_terminal {H : Type}
    {B : H → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M)}
    {ε : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞} {N t : ℕ}
    (hB : Terminal p B ε N) (htN : t + 3 * 920 ≤ N) (h : H)
    (d : Multiset (@Security.ForsPrice.View p.params))
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop) (I : Store p M → Prop)
    (o : Output)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (B h d ∪ contactJ (M := M) π p P T y f) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    letI := p.params
    paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (B h d) ρ) (6 * ε d * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 42)⁻¹) :=
  paid_le_of π p P T y f m₀ (B h d) (hB.up h d) (hB.fin d) (hB.fresh h d) htN Inv I o hx ρ hs hg

/-- **The reserve with no terminal mass** is `(k √r + e) √w`: the entry cost of the verify
coefficient `k` at rate `r` and the fixed term `e`. -/
theorem reserve_zero_eq (r w k e : ℝ≥0∞) :
    Cut.reserve 0 (r * w) w k e = (k * r ^ (2⁻¹ : ℝ) + e) * w ^ (2⁻¹ : ℝ) := by
  unfold Cut.reserve
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_add,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), add_mul, mul_assoc]

end leanSphincs.QuantumGame.Qrpm.Book
