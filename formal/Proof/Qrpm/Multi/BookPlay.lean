module

public import Proof.Qrpm.Multi.BookLayer
public import Proof.Qrpm.Multi.StartBank
public import Proof.Qrpm.Multi.Award

@[expose] public section

/-!
# The joint book pays the surviving bank and judge

The metered tagged induction (`metered_backward`) of the joint book `bookₙ`, with the direct layer
`simLayer m₀ π` (the compiled six-call simulation of one source layer) and both forecasts of the
same valuation. Of the four laws of `MeterRules`:

* `prim` and `layer` are proved here (`bookₙ_prim`, `bookₙ_layer`): a local instrument keeps the
  book; a layer of width `P` is paid `6 √P` once, by the pointwise fresh step at `B7` averaged over
  the forecast;
* the terminal law (`BookLeaf`) and the signing law (`BookRequest`) are the contracts of the
  judge and of the tagged signer; `bookₙ_rules` assembles the four.

`book_award`: on a prepared world of `n ≤ 2^40` users with distinct public words (the flag
`Function.Injective A` stays a hypothesis, outside every average), from an entry state that is
valid with all `q` layers and all `t = attempts p n B` attempts and whose live databases lie on the
global trial registry (zero initial bank at the start hardware `startHwJ`), every valuation of a
bounded adversary unfolding along `simLayer` satisfies

`val ≤ bankAmp P q t d★ fSign ² · wt`,
`bankAmp P q t d φ = (6 q √P + 4096) √(6 (u + d + 2^-168)) + 2^-42 + t φ`,

at the forecast price `d★ = forecastPrice p n B` (the minimum of the pooled and separate
analyses, taken after both full inequalities) and the per-attempt fee `fSign p`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut Spec Private StaticWave
  leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round JointKey)
open leanSphincs.QuantumGame.Parallel (reg)
open leanSphincs.QuantumGame.Parallel.Qrpm (increment)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ}

/-- The tagged source trees of a width-`P` permutation adversary of `n` users. -/
abbrev RpmTree (n P : ℕ) (A : QReg) : Type 1 :=
  SourceTree n (reg P (rpmReg (QuantumBridge.X × QuantumBridge.Z)))
    (QuantumComp₂.Leaf U (Forgery n)) A

section rules

variable {p : Profile} {Q H : Type}
  (val : ∀ {A : QReg}, RpmTree n P A → CtxJ n → SubState (A × QReg.of (StoreJ p n M)) → ℝ≥0∞)
  (iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n))
  (book : MeterBook (QReg.of (StoreJ p n M)) (CtxJ n) H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n (Fin P → Bool) → ℕ)

/-- **The terminal law** of a book (the judge's contract, `MeterRules.leaf`). -/
def BookLeaf (eligible : (Q → ℕ) → Fin n → Prop) : Prop :=
  ∀ {A : QReg} (x : QuantumComp₂.Leaf U (Forgery n) A) g (cl : CtxJ n) h r cap
    (ρ : SubState (A × QReg.of (StoreJ p n M))),
    eligible cap x.2.1 → book.valid g cl h r cap ρ → val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g 0 r cap ρ

/-- **The signing law** of a book (the tagged signer's contract, `MeterRules.request`). -/
def BookRequest (allows : (Q → ℕ) → Fin n → Prop) : Prop :=
  ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) g (cl : CtxJ n) h r cap
    (ρ : SubState (A × QReg.of (StoreJ p n M))), allows cap u →
    book.valid g cl h (r+1) cap ρ →
    ∀ f : CtxJ n → Resp → SubState (QReg.of (U × E) × QReg.of (StoreJ p n M)) → ℝ≥0∞,
      (∀ c' r', Payoff (f c' r')) →
      (∀ c' r' g' τ, book.valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r' τ ^ (2⁻¹ : ℝ) ≤ book.bound c g' h r (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c g h (r+1) cap ρ

end rules

section book

variable {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {A : Fin n → Word}
  {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X} {f : JointKey}
  {F : Hw QuantumBridge.X QuantumBridge.Z} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
  {B : Triple.Registry QuantumBridge.X QuantumBridge.Z} {Q : Type}
  {val : ∀ {A : QReg}, RpmTree n P A → CtxJ n → SubState (A × QReg.of (StoreJ p n M)) → ℝ≥0∞}
  {iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n)}

/-- **The four laws of the joint book**: local and layer laws proved, terminal and signing laws
supplied. -/
theorem bookₙ_rules (hA : Function.Injective A) (hπ : PermGood π 18) (hS : Short.SparseLines π)
    (hF : dbGrade F ≤ 2 ^ 119) (m₀ : Finset (@Coord p.params n) × (Fin n → M))
    (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)
    {cost : Q → TaggedPort n (Fin P → Bool) → ℕ}
    (leaf : BookLeaf (P := P) val (bookₙ π p A T y f F t B P Tp res) (increment P)
      (fun cap ↦ Tp.Eligible (res cap)))
    (req : BookRequest (P := P) iss (bookₙ π p A T y f F t B P Tp res) (increment P) cost
      (fun cap ↦ Tp.Allows (res cap))) :
    MeterRules val (simLayer m₀ π) iss (bookₙ π p A T y f F t B P Tp res) (increment P) cost
      (fun cap ↦ Tp.Eligible (res cap)) (fun cap ↦ Tp.Allows (res cap)) where
  leaf x g cl h r cap ρ he hv := leaf x g cl h r cap ρ he hv
  prim o g cl h r cap ρ hv := bookₙ_prim Tp res o g cl h r cap ρ hv
  layer d E e g cl h r cap ρ hv := bookₙ_layer Tp res hA hπ hS hF m₀ d E e g cl h r cap ρ hv
  request u m E e g cl h r cap ρ hc hv f hf hk := req u m E e g cl h r cap ρ hc hv f hf hk

end book

/-- The journals of the entry state disclose nothing. -/
theorem seenₙ_start (p : Profile) :
    @Shared.seenₙ p.params n (fun _ ↦ @Journal.start p.params) = 0 :=
  rfl

/-- **The surviving bank and judge of a prepared world.** For a bounded adversary of `n ≤ 2^40`
users with distinct public words on a prepared world, a valuation unfolding along the direct layer
`simLayer m₀ π`, with the terminal and signing laws of both forecast books, is at most
`bankAmp P q t d★ fSign ² · wt ρ` from every valid entry state whose live databases lie on the
global trial registry. -/
theorem book_award (p : Profile) {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
    {f : JointKey} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
    (hA : Function.Injective A) (hU : UsableAll π p A T y f t) (hn : 0 < n) (hn40 : n ≤ 2 ^ 40)
    (m₀ : Finset (@Coord p.params n) × (Fin n → M))
    {val : ∀ {A : QReg}, RpmTree n P A → CtxJ n → SubState (A × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    {iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n)} (hv : Unfolds val (simLayer m₀ π) iss)
    (leafP : BookLeaf (P := P) val (poolBookₙ π p A T y f (letI := p.params; startHwJ (mats p A T) y π f t)
      t (letI := p.params; gReg (mats p A T) y π t) P) (increment P) (fun _ _ ↦ True))
    (reqP : BookRequest (P := P) iss (poolBookₙ π p A T y f (letI := p.params; startHwJ (mats p A T) y π f t)
      t (letI := p.params; gReg (mats p A T) y π t) P) (increment P) pooledCost (fun cap _ ↦ 0 < cap ()))
    (leafS : BookLeaf (P := P) val (sepBookₙ π p A T y f (letI := p.params; startHwJ (mats p A T) y π f t)
      t (letI := p.params; gReg (mats p A T) y π t) P) (increment P) (fun cap u ↦ 0 < cap u))
    (reqS : BookRequest (P := P) iss (sepBookₙ π p A T y f (letI := p.params; startHwJ (mats p A T) y π f t)
      t (letI := p.params; gReg (mats p A T) y π t) P) (increment P) separateCost (fun _ _ ↦ True))
    {a : Adversary n P (rpmReg (QuantumBridge.X × QuantumBridge.Z))} {q B : ℕ}
    (ha : Capped a q B p.limit) (pk : Fin n → PK) (ρ : SubState (U × QReg.of (StoreJ p n M)))
    (hi : Pages.ValidJ π p A T y f t (letI := p.params; gReg (mats p A T) y π t) (2 ^ 155)
      (6 * P * q) (fun _ ↦ @Journal.start p.params) [] (fun _ ↦ none) (attempts p n B) ρ)
    (hρ : ∀ a, ρ.matrix a a ≠ 0 → OnRegistry p A T y π t a.2.1) :
    val (a pk) ([], fun _ ↦ none) ρ ≤
      bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2 * wt ρ := by
  let _ := p.params
  have hπ : PermGood π 18 := (hU.user ⟨0, hn⟩).perm
  have hS := hU.sparseLines ⟨0, hn⟩
  have hF := (dbGrade_startJ_profile p hn40 (mats p A T) y π f t.2.1 t.2.2 t.1).trans
    (by norm_num : (2 : ℕ) ^ 105 ≤ 2 ^ 119)
  have h0 : ∀ {Q : Type} (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)
      (cap : Q → ℕ),
      tapeBank Tp res (@Shared.seenₙ p.params n)
        (evₙ π p A T y (startHwJ (mats p A T) y π f t) t) (fun _ ↦ @Journal.start p.params) cap ρ
        = 0 := fun Tp res cap ↦ by
    unfold tapeBank Tapes.expect
    simp only [evₙ_start_eq_zero hA hU hρ, avg_const]
  have hr : ∀ d, @price6ₙ p.params n d ≤ freshRate rateFloor d := fun _ ↦ le_rfl
  exact profile_fSign_sq p rfl hv
    (bookₙ_rules hA hπ hS hF m₀ _ _ leafP reqP) (bookₙ_rules hA hπ hS hF m₀ _ _ leafS reqS)
    hr hr le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ha pk _ _ _ ρ hi (h0 _ _ _) (seenₙ_start p) hi
    (h0 _ _ _) (seenₙ_start p)

end leanSphincs.QuantumGame.Multi.Qrpm

end
