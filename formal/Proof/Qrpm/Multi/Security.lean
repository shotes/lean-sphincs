module

public import Proof.Qrpm.Multi.Issue
public import Proof.Qrpm.Multi.Policy
public import Proof.Quantum.Multi.Within

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge
open scoped ENNReal

/-- The two budget policies apply to the same joint machine. In particular no averaging
or guessing of a target user intervenes between the physical scan and the forecast. -/
theorem issues_of_usable {n : ℕ} (P : ℕ) {M : Type} [Fintype M] [DecidableEq M]
    (us : Req → Mark M) (m₀ : Fin n → M) {π : Equiv.Perm (X × Z)} {p : Profile}
    {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X}
    {f : JointKey} {t : _root_.Quantum.SpongeKeys X Z} (hA : Function.Injective A)
    (hn : n ≤ 2^40) (hu : UsableAll π p A T y f t) :
    Issues us m₀ π p A (worldOf p T y f) t P := by
  let _ := p.params
  let w := worldOf p T y f
  have h : UsableAll π p A (table w) (ys w) (fs w) t := by
    simp only [w, worldOf, table_assign, ys_assign, fs_assign]
    exact hu
  exact ⟨request_ruleₙ_pool π p P A w t us m₀ h hA hn, request_ruleₙ_sep π p P A w t us m₀ h hA hn⟩

/-- Direct parallel permutation access at the tighter adaptive forecast price. The counted
game is the uncounted game of adversaries bounded on all paths (`Secure.of_bounded`); the
stop is applied once, before any parallel request is expanded. -/
theorem secure_forecast (p : Profile) (n B P : ℕ) (ht : B ≤ n * 2^27) :
    Secure n P Parallel.Rpm (uniform (PermWorld n)) (permutations P) (permHonest p) B p.limit
      (fun q ↦ min 1 (amendedRaw p n B P q (forecastPrice p n B))) :=
  Secure.of_bounded fun _ _ ha ↦ public_forecast p ⟨ha, ht⟩ fun h₀ hn hw b hb ↦ by
    let us : Req → Mark Unit := fun _ _ _ u _ ↦ u
    let m₀ : Fin n → Unit := fun _ ↦ ()
    refine monitored_of_split p us m₀ hb (split_of_pays p us m₀ b ?_)
    intro T A y π f hA _ t hu he
    exact pays_of_issues us m₀ hb hA h₀ hn hw hu he (issues_of_usable P us m₀ hA hn hu)

/-- Direct parallel strong unforgeability for a total signing cap at most `n * p.limit`,
with arbitrary width and depth, at the public certified price. -/
theorem secure (p : Profile) (n B P : ℕ) (ht : B ≤ n * p.limit) :
    Secure n P Parallel.Rpm (uniform (PermWorld n)) (permutations P) (permHonest p) B p.limit
      (curve p n B P) :=
  fun q a ↦ by
    have h := secure_forecast p n B P (ht.trans (Nat.mul_le_mul_left n (limit_le_room p))) q a
    simp only [amendedRaw, extraFee, ite_eq_left ht, add_zero] at h
    exact h.trans (forecast_le_curve p n B P q)

end leanSphincs.QuantumGame.Multi.Qrpm
