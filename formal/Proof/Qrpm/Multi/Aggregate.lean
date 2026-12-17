module

public import Proof.Qrpm.Multi.Pruned
public import Proof.Qrpm.Multi.ShadowAggregate
public import Proof.Qrpm.Multi.Projection

@[expose] public section

/-!
# The sector join of the multi-user QRPM shadow

On every world `(T, A, y, π, f)` with injective public words and the joint load certificate, the
three-stage split of the common initial database (`Stages.le_avg`, with the static predicate
`UsableAll ∧ enabledₙ ∧ Ok'` turned into `exceptionalₙ` by `le_sector_exceptional`) bounds the
pruned game by the weighted sector payoff of the restricted clear family on the non-contact part,
the exceptional weight (the triples outside the joint prepared world, a disabled extra layer
`¬enabledₙ`, the surcharge `G N L u`) and the contact residual of the pruned game itself
(`SectorSplitHyp`).

**The join** (`sector_total`): with the injectivity indicator kept inside every average,

`√E[1_inj · compressed] ≤ √(E[1_inj · sector] + E_book)
  + √E[1_inj · uncutContact] + 2 √S + √E_cut`,

where `S` is the scan credit `liveCredit` and `E_book` is the ledger's `bookCost` at the count
majorants `roundBound n`, `trialBound n`, `labelBound n`, `singleBound n`: the exceptional weight
averages to `preparedCost n + disabledCost n (singleBound n) + G N L u` (`avg_exceptionalₙ_le`,
`avg_disabled_le`), a part of `bookCost` (`exceptional_le_bookCost`). A disabled extra layer is
paid on the bare flag with the entering key outside and `π`, `k'` uniform inside, over the
common `f`-average (`avg_disabled_le`). This holds for every `n`. The contact term is compared
once against the uncut game
(`cut_total`), never per tape or user; the exceptional weight is averaged once over the common
world (`avg_exceptionalₙ_le`), the joint conditions not conditioned on a successful preparation.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Sponge

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) {n P : ℕ} (us : Req → Mark M)
  (m₀ : Fin n → M) (b : Multi.Adversary n P Parallel.Rpm)

/-- **The sector split at one ready world**: the pruned game is at most the weighted sector payoff
`Gv`, the exceptional weight and the contact residual of the pruned game. -/
def SectorSplitHyp
    (Gv : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (J : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → Set (@Storeₙ p.params M n)) : Prop :=
  ∀ T A y π f, Function.Injective A → CutGood p A T y π f →
    prunedAtₙ π p A (worldOf p T y f) us m₀ b ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦ Gv T A y π f k k' h) +
        exceptionalₙ π p A T y f (enabledₙ π p A (worldOf p T y f)) +
        contactAtₙ π p A (worldOf p T y f) us m₀ b (J T A y π f) (clearAt π p A (worldOf p T y f))

variable {p us m₀ b}

/-- **A disabled extra layer** costs `disabledCost n (singleBound n)` once, averaged over the
common world with the injectivity indicator of the public words inside: the flag reads only the
words, `π` and the shared keys `f`, whose average keeps the entering key outside and `π`, `k'`
uniform inside (`avg_keys_disabled_le`). -/
theorem avg_disabled_le :
    (avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧ ¬enabledₙ π p A (worldOf p T y f))) ≤
      disabledCost n (singleBound n) := by
  let _ := p.params
  refine avg_le fun A ↦ avg_le fun T ↦ ?_
  by_cases hA : Function.Injective A
  · simp only [hA, true_and, enabledₙ, worldOf, fs_assign, avg_const]
    exact avg_keys_disabled_le p A hA
  · simp only [hA, false_and, not_false_eq_true, flag_false, avg_const]
    exact zero_le

/-- **The sector join**: the compressed game of all users against the averaged sector payoff, the
exceptional weight, the uncut contact, the cut estimate and the failure of the load certificate. -/
theorem sector_total {q B : ℕ}
    (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit)
    (Gv : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (J : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → Set (@Storeₙ p.params M n))
    (hsplit : SectorSplitHyp p us m₀ b Gv J) :
    (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun f : JointKey ↦ flag (Function.Injective A) *
          compressedAtₙ π p A (worldOf p T y f) us m₀ b) ^ (2⁻¹ : ℝ) ≤
      ((avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) *
            avg (fun k ↦ avg fun k' ↦ avg fun h ↦ Gv T A y π f k k' h)) +
        bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n)) ^ (2⁻¹ : ℝ) +
      (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) *
            contactAtₙ π p A (worldOf p T y f) us m₀ b (J T A y π f) (fun _ _ _ ↦ Set.univ))
        ^ (2⁻¹ : ℝ) +
      2 * liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) + cutCost p n ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  refine (cut_total p us m₀ b hb
    (fun T A y π f ↦ avg (fun k ↦ avg fun k' ↦ avg fun h ↦ Gv T A y π f k k' h) +
      exceptionalₙ π p A T y f (enabledₙ π p A (worldOf p T y f))) J hsplit).trans
    (add_le_add (add_le_add (add_le_add (Compare.root_mono ?_) le_rfl) le_rfl) le_rfl)
  simp only [mul_add, avg_add]
  refine add_le_add le_rfl ?_
  have e : (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun f : JointKey ↦ flag (Function.Injective A) *
          exceptionalₙ π p A T y f (enabledₙ π p A (worldOf p T y f))) =
      avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦
          flag (Function.Injective A) *
            exceptionalₙ π p A T y f (enabledₙ π p A (worldOf p T y f)) :=
    (avg_comm _).trans (avg_congr fun A ↦ avg_congr fun T ↦ avg_comm _)
  rw [e]
  exact (avg_exceptionalₙ_le p (fun A T π y f ↦ enabledₙ π p A (worldOf p T y f))
    avg_disabled_le).trans (exceptional_le_bookCost n)

end leanSphincs.QuantumGame.Multi.Qrpm
