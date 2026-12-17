module

public import Proof.Qrpm.Multi.Bank
public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Multi.Port
public import Proof.Qrpm.Multi.Reserve
public import Proof.Qrpm.Multi.Arithmetic

@[expose] public section

/-!
# The metered book of `n` users

The book of the metered tagged induction on the common store `StoreJ p n M`, with one journal per
user as record and the chronological tagged log and tagged memo as classical context
(`CtxJ n`). It is the forecast-averaged metered book (`meterTape`) of

* the disclosures `seenₙ j` of the journals;
* the bank event `evₙ π p A T y F t`, the mass of the joint short event `B7` at the completed
  disclosure vector;
* the rate `price6ₙ d = 6 (2^-160 + topPrice d + 2^-168)`, one rate for the whole layer;
* the validity `validBookₙ`: `ValidJ` of the common store under the ceiling `2^155`, with the physical
  room `6 P h` of the `h` remaining direct layers of width `P` and the `r` remaining attempts;
* verifier coefficient `4096`, fixed terminal amplitude `2^-42` and per-attempt fee `fSign p`.

`poolBookₙ` (one residual for all users) and `sepBookₙ` (one residual per user) are the two
forecasts of the same process.

* `bookₙ_bank`, `bookₙ_rate`, `bookₙ_bound`: the reserve
  `√bank + (4096 + h c) √(rate wt) + (2^-42 + r fSign) √wt`;
* `mass_le_bookₙ_bank`, `price6ₙ_le_bookₙ_rate`: terminal domination on eligible coordinates;
* `bookₙ_bank_eq_zero`: zero bank on a register sector outside the event at every completion.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut Spec Private StaticWave leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round JointKey)
open scoped ENNReal Classical

/-- The classical context of the joint book: the tagged log and the tagged memo. -/
abbrev CtxJ (n : ℕ) : Type := Multi.Log n × Keyed.Memo (Keyed.Key n)

section book

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
  (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → QuantumBridge.X) (f : JointKey)
  (F : Hw QuantumBridge.X QuantumBridge.Z) (t : SpongeKeys QuantumBridge.X QuantumBridge.Z)
  (B : Triple.Registry QuantumBridge.X QuantumBridge.Z) (P : ℕ)

/-- **Validity**: `ValidJ` of the common store under the ceiling `2^155`, with room for the `6 P h`
physical calls of the remaining layers and the `r` remaining attempts. The residual capacity is
unused. -/
def validBookₙ {Q : Type} : ∀ {D : QReg}, (Fin n → @Journal p.params) → CtxJ n → ℕ → ℕ → (Q → ℕ) →
    SubState (D × QReg.of (StoreJ p n M)) → Prop :=
  fun j cl h r _ ρ ↦ Pages.ValidJ π p A T y f t B (2 ^ 155) (6 * P * h) j cl.1 cl.2 r ρ

/-- **The joint book of a forecast** `Tp` at the residual map `res`. -/
noncomputable def bookₙ {Q : Type} (Tp : Tapes n (@ForsPrice.View p.params))
    (res : (Q → ℕ) → Tp.Res) :
    MeterBook (QReg.of (StoreJ p n M)) (CtxJ n) (Fin n → @Journal p.params) Q :=
  meterTape Tp res (@Shared.seenₙ p.params n) (evₙ π p A T y F t) (@price6ₙ p.params n)
    (validBookₙ π p A T y f t B P) 4096 ((2 : ℝ≥0∞) ^ 42)⁻¹ (fSign p)

/-- **The pooled book**: one residual capacity for all users. -/
noncomputable def poolBookₙ :
    MeterBook (QReg.of (StoreJ p n M)) (CtxJ n) (Fin n → @Journal p.params) Unit :=
  bookₙ π p A T y f F t B P (@Tapes.pooled n (@ForsPrice.View p.params) _ _) pooledRes

/-- **The separate book**: one residual capacity per user. -/
noncomputable def sepBookₙ :
    MeterBook (QReg.of (StoreJ p n M)) (CtxJ n) (Fin n → @Journal p.params) (Fin n) :=
  bookₙ π p A T y f F t B P (@Tapes.separate n (@ForsPrice.View p.params) _ _) separateRes

variable {π p A T y f F t B P} {Q : Type} {Tp : Tapes n (@ForsPrice.View p.params)}
  {res : (Q → ℕ) → Tp.Res}

theorem bookₙ_valid {D : QReg} {j : Fin n → @Journal p.params} {cl : CtxJ n} {h r : ℕ}
    {cap : Q → ℕ} {ρ : SubState (D × QReg.of (StoreJ p n M))} :
    (bookₙ π p A T y f F t B P Tp res).valid j cl h r cap ρ ↔
      Pages.ValidJ π p A T y f t B (2 ^ 155) (6 * P * h) j cl.1 cl.2 r ρ :=
  Iff.rfl

theorem bookₙ_bank {D : QReg} (j : Fin n → @Journal p.params) (cap : Q → ℕ)
    (ρ : SubState (D × QReg.of (StoreJ p n M))) :
    (bookₙ π p A T y f F t B P Tp res).bank j cap ρ =
      Tp.expect (res cap) (@Shared.seenₙ p.params n j) fun d ↦ evₙ π p A T y F t j d ρ :=
  rfl

theorem bookₙ_rate (j : Fin n → @Journal p.params) (cap : Q → ℕ) :
    (bookₙ π p A T y f F t B P Tp res (M := M)).rate j cap =
      Tp.expect (res cap) (@Shared.seenₙ p.params n j) (@price6ₙ p.params n) :=
  rfl

theorem bookₙ_bound {D : QReg} (c : ℝ≥0∞) (j : Fin n → @Journal p.params) (h r : ℕ)
    (cap : Q → ℕ) (ρ : SubState (D × QReg.of (StoreJ p n M))) :
    (bookₙ π p A T y f F t B P Tp res).bound c j h r cap ρ =
      reserve (Tp.expect (res cap) (@Shared.seenₙ p.params n j) fun d ↦ evₙ π p A T y F t j d ρ)
        (Tp.expect (res cap) (@Shared.seenₙ p.params n j) (@price6ₙ p.params n) * wt ρ) (wt ρ)
        (4096 + h * c) (((2 : ℝ≥0∞) ^ 42)⁻¹ + r * fSign p) :=
  rfl

/-- Every completion contains the disclosures of the selected eligible user. -/
theorem mass_le_bookₙ_bank {D : QReg} (j : Fin n → @Journal p.params) (cap : Q → ℕ)
    (ρ : SubState (D × QReg.of (StoreJ p n M))) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hd : ∀ e, (∀ i, Tp.Eligible (res cap) i → @Shared.seenₙ p.params n j i ≤ e i) → d ≤ e) :
    evₙ π p A T y F t j d ρ ≤
      (bookₙ π p A T y f F t B P Tp res).bank j cap ρ :=
  let _ := p.params
  Tapes.le_expect fun e he ↦ evₙ_mono j ρ (hd e he)

/-- The selected user's current rate is below the forecast rate. -/
theorem price6ₙ_le_bookₙ_rate (j : Fin n → @Journal p.params) (cap : Q → ℕ)
    (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hd : ∀ e, (∀ i, Tp.Eligible (res cap) i → @Shared.seenₙ p.params n j i ≤ e i) → d ≤ e) :
    @price6ₙ p.params n d ≤
      (bookₙ π p A T y f F t B P Tp res (M := M)).rate j cap :=
  let _ := p.params
  Tapes.le_expect fun e he ↦ price6ₙ_mono (hd e he)

/-- **Zero bank** on a register sector outside the event at every completion. -/
theorem bookₙ_bank_eq_zero {D : QReg} {ρ : SubState (D × QReg.of (StoreJ p n M))}
    (j : Fin n → @Journal p.params)
    (h : ∀ a, ρ.matrix a a ≠ 0 → ∀ d, a.2 ∉ bookBad7ₙ π p A T y F t j d) (cap : Q → ℕ) :
    (bookₙ π p A T y f F t B P Tp res).bank j cap ρ = 0 := by
  rw [bookₙ_bank]
  unfold Tapes.expect
  simp only [evₙ_eq_zero j h, avg_const]

end book

end leanSphincs.QuantumGame.Multi.Qrpm

end
