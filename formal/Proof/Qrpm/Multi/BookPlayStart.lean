module

public import Proof.Qrpm.Multi.BookPlay
public import Proof.Qrpm.Multi.Entry
public import Proof.Qrpm.Multi.PreparedHardware

@[expose] public section

/-!
# The sector award at the joint entry

`book_award` at the actual entry `startJ` of the joint book (the joint setup state cut by the one
static trial sector of the global registry): on a prepared world the entry is valid with all `q`
layers of width `P` (`P q ≤ 2^151`) and all `attempts p n B` attempts (`validJ_startJ_budget`), and
its live databases lie on the global registry (`startJ_onRegistry`), so the bank starts at zero.
What remains are the terminal and signing laws of both forecast books.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut Spec Private StaticWave
  leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round JointKey)
open leanSphincs.QuantumGame.Parallel.Qrpm (increment)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ}

/-- **The sector award at the entry.** For a bounded adversary of `0 < n ≤ 2^40` users with
distinct public words on a prepared world, `P q ≤ 2^151`, a valuation unfolding along the direct
layer `simLayer m₀ π` with the terminal and signing laws of both forecast books is at most
`bankAmp P q t d★ fSign ² · wt` at the entry `startJ`. -/
theorem book_award_start (p : Profile) {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
    {f : JointKey} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}
    (hA : Function.Injective A) (hU : UsableAll π p A T y f t) (hn : 0 < n) (hn40 : n ≤ 2 ^ 40)
    (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (m₁ : Fin n → M)
    {val : ∀ {A : QReg}, RpmTree n P A → CtxJ n → SubState (A × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    {iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n)} (hv : Unfolds val (simLayer m₀ π) iss)
    (leafP : BookLeaf (P := P) val (poolBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) P) (increment P) (fun _ _ ↦ True))
    (reqP : BookRequest (P := P) iss (poolBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) P) (increment P)
      pooledCost (fun cap _ ↦ 0 < cap ()))
    (leafS : BookLeaf (P := P) val (sepBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) P) (increment P) (fun cap u ↦ 0 < cap u))
    (reqS : BookRequest (P := P) iss (sepBookₙ π p A T y f
      (letI := p.params; startHwJ (mats p A T) y π f t) t (regJ π p A T y t) P) (increment P)
      separateCost (fun _ _ ↦ True))
    {a : Adversary n P (rpmReg (QuantumBridge.X × QuantumBridge.Z))} {q B : ℕ}
    (ha : Capped a q B p.limit) (hPq : P * q ≤ 2 ^ 151) (pk : Fin n → PK) :
    val (a pk) ([], fun _ ↦ none) (startJ π p A T y f t m₁) ≤
      bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2 *
        wt (startJ π p A T y f t m₁) :=
  book_award p hA hU hn hn40 m₀ hv leafP reqP leafS reqS ha pk _
    (validJ_startJ_budget hU.capJ_injective hU.offW_fullJ hn40 hPq)
    (fun a ha ↦ startJ_onRegistry hU.capJ_injective a ha)

end leanSphincs.QuantumGame.Multi.Qrpm

end
