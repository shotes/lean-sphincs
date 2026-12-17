module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Parallel.Double

@[expose] public section

/-!
# Multi-user coherent choice at width `P` from direct layers of width `2 * P`

`Parallel.double e D` replaces each coherent-choice layer of width `P` by one direct layer of
width `2 * P` at the paired port vector, routing each slot to its two lanes and the dummy of the
other port (`Proof.Quantum.Parallel.Double`). If every sampled action fixes the dummies, the
lifted tagged compiler `widen e D` keeps the fixed-world law of forgery and tagged log
(`lawOf_widen`), the depth and the total and target signing caps (`bounded_widen`), and transfers
a multi-user bound at width `2 * P` to coherent choice at width `P` (`secure_widen`), with the same
users, depth, caps and bound.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {Ω : Type} {R : Bool → QReg} {C : QReg} {n P : ℕ}
  (e : C ≃ R false ⊕ R true) (D : Choice.Dummies R)

/-- The widened adversary. -/
noncomputable def widen (a : Adversary n P (Parallel.choiceFam C)) : Adversary n (2 * P) R :=
  compile (Parallel.double e D) a

/-- **Fixed-world law**: forgery, selected user and chronological tagged signing log. -/
theorem lawOf_widen {A : QuantumGame.Action R} (hD : D.Fixed A) (h : Honest n)
    (a : Adversary n P (Parallel.choiceFam C)) :
    lawOf (Parallel.oracle (2 * P) A) h (widen e D a) =
      lawOf (Parallel.oracle P (Choice.choiceAct e A)) h a := by
  rw [widen, lawOf_compile, Parallel.oracle_double e D hD]

theorem winOf_widen {A : QuantumGame.Action R} (hD : D.Fixed A) (h : Honest n)
    (a : Adversary n P (Parallel.choiceFam C)) :
    winOf (Parallel.oracle (2 * P) A) h (widen e D a) =
      winOf (Parallel.oracle P (Choice.choiceAct e A)) h a := by
  rw [winOf, winOf, lawOf_widen e D hD]

/-- The same depth, total signing cap and target signing cap. -/
theorem bounded_widen {a : Adversary n P (Parallel.choiceFam C)} {q B s : ℕ}
    (ha : Bounded a q B s) : Bounded (widen e D a) q B s := by
  have hb := bounded_compile (Parallel.double e D) ha
  rwa [one_mul] at hb

theorem sampledWin_widen (μ : Distribution Ω) {A : Ω → QuantumGame.Action R}
    (hD : ∀ w, D.Fixed (A w)) (h : Ω → Honest n) (a : Adversary n P (Parallel.choiceFam C)) :
    sampledWin μ (fun w ↦ Parallel.oracle (2 * P) (A w)) h (widen e D a) =
      sampledWin μ (fun w ↦ Parallel.oracle P (Choice.choiceAct e (A w))) h a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_widen e D (hD w) (h w) a)

/-- **Security transfer, `(2 P, q)`.** A multi-user bound for direct layers of width `2 * P` at
the paired port vector, with sampled actions fixing the dummies, holds for coherent-choice layers
of width `P` with the same users, depth, total and target signing caps and bound. -/
theorem secure_widen {μ : Distribution Ω} {A : Ω → QuantumGame.Action R}
    (hD : ∀ w, D.Fixed (A w)) {h : Ω → Honest n} {B s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure n (2 * P) R μ (fun w ↦ Parallel.oracle (2 * P) (A w)) h B s bound) :
    Secure n P (Parallel.choiceFam C) μ
      (fun w ↦ Parallel.oracle P (Choice.choiceAct e (A w))) h B s bound :=
  Secure.of_bounded fun q a ha ↦ (sampledWin_widen e D μ hD h a).symm.trans_le
    (hs.apply_bounded q (widen e D a) (bounded_widen e D ha))

end leanSphincs.QuantumGame.Multi
