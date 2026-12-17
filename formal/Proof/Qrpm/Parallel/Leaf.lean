module

public import Proof.Qrpm.Parallel.Judge
public import Proof.Qrpm.Assembly.JudgeBookLeaf
public import Proof.Qrpm.Assembly.JudgeBookSupp
public import Proof.Qrpm.Assembly.JudgeCasesLeaf
public import Proof.Qrpm.Parallel.ShortFresh
public import Proof.Qrpm.Parallel.ShortLeaf
public import Proof.Qrpm.Parallel.Account

@[expose] public section

/-!
# The terminal leaf of the parallel book

`leaf_at`: the `leaf` rule for the book account `accountWith B (6 ε) v C room` over a terminal
family `B` (`Terminal B ε N`), every verify coefficient `v ≥ 2¹²`, every grade ceiling `C` with
`C + 3 · 920 ≤ N` and every physical room, from held judge leaves in `B j j.seen ∪ contactJ` on the
journals fitting the output's log. The support comes from the book state (`supp_of_state`), the
grade from the room under the ceiling (`Room.supported_live_grade`), and the bound from
`leaf_of_bound`.

The short instance: `terminal_bad7` (the short shadow event `B7 = bad7` is terminal below
`judgeCeil = 2¹⁵⁵ + 3 · 920` entries at the common rate `shortCeil d = u + price d + 2⁻¹⁶⁸`, on a
permutation with `PermGood π 18` and sparse lines), and `leaf6`: the `leaf` rule for
`accountWith bad7 (6 shortCeil) v 2¹⁵⁵ room`, with the held short leaf `JudgeCases.leaf_held7`;
`leaf_account6`: the same rule for the parallel account `account6 v room`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning Judge Qrom.Assembly.JudgeLeaf
open scoped Classical ENNReal Kronecker

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)

/-- **The terminal leaf of the book account over a terminal family**, at every verify coefficient
`v ≥ 2¹²`, grade ceiling `C` with `C + 3 · 920 ≤ N` and physical room. -/
theorem leaf_at
    (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    {ε : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞} {N C : ℕ}
    (hB : Terminal p B ε N) (hCN : C + 3 * 920 ≤ N) {v : ℝ≥0∞} (hv : 2 ^ 12 ≤ v)
    (room : ℕ → ℕ)
    (hheld : ∀ (o : Output) (j : @Journal p.params) mo (L : List Trial.Call),
      (letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j o.2 mo) →
      Saved π p P T y f j L →
      letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (B j j.seen ∪ contactJ (M := M) π p P T y f)
          (fun Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1)
          (JudgeCases.leafI (M := M) π p P T y f t j L) Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) []) :
    ∀ (o : Output) (j : @Journal p.params) mo q s (ρ : SubState (U × Store p M)),
      (accountWith (M := M) π p P T y f t B (fun d ↦ 6 * ε d) v C room).valid j o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (accountWith (M := M) π p P T y f t B (fun d ↦ 6 * ε d) v C room).bound j q s ρ := by
  let := p.params
  refine leaf_of_bound π p P T y f m₀ _ Journal.seen B hB.mono hB.up ε hB.fin hB.fresh hCN
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hv le_rfl ?_
  intro o j mo q s ρ hv
  obtain ⟨L, hsaved, hroom, hst⟩ := ValidAt.live hv
  obtain ⟨n, hn, hgr⟩ := hroom.space
  refine ⟨fun Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1,
    JudgeCases.leafI (M := M) π p P T y f t j L, hheld o j mo L (ValidAt.fits hv) hsaved,
    (supp_of_state π p P T y f t hst).mono fun _ hs ↦
      ⟨hs.1, hs.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩, ?_⟩
  exact (Room.supported_live_grade p (material p P T) π y f hgr).imp fun a ha ↦
    le_trans (Set.mem_Iic.1 ha) (by omega)

/-- **The short shadow event is terminal** below `judgeCeil` entries at the common rate
`u + price d + 2⁻¹⁶⁸`. -/
theorem terminal_bad7 (hπ : PermGood π 18) (hS : Short.SparseLines π) :
    Terminal p (Short.bad7 (M := M) π p P T y f t) (fun d ↦ letI := p.params; Short.shortCeil d)
      Short.judgeCeil where
  mono _ _ _ h := Short.bad7_mono h
  up _ _ W m := Short.upClosed_slice_bad7 W m
  fin d := letI := p.params; Short.shortCeil_ne_top d
  fresh _ _ W m := letI := p.params
    Short.freshBound_slice_shadow7_judge hπ hS Short.dbGrade_startHw_le W m

/-- **The terminal leaf of the parallel book** over the short shadow event, at every verify
coefficient `v ≥ 2¹²` and physical room, under the live ceiling `2¹⁵⁵`. -/
theorem leaf6 (hP : Prepared π p P T y f t) (hS : Short.SparseLines π)
    (hSur : letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)
    {v : ℝ≥0∞} (hv : 2 ^ 12 ≤ v) (room : ℕ → ℕ) :
    ∀ (o : Output) (j : @Journal p.params) mo q s (ρ : SubState (U × Store p M)),
      (accountWith (M := M) π p P T y f t (Short.bad7 (M := M) π p P T y f t)
        (fun d ↦ 6 * (letI := p.params; Short.shortCeil d)) v (2 ^ 155) room).valid j o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (accountWith (M := M) π p P T y f t (Short.bad7 (M := M) π p P T y f t)
          (fun d ↦ 6 * (letI := p.params; Short.shortCeil d)) v (2 ^ 155) room).bound j q s ρ :=
  leaf_at π p P T y f t m₀ _ (terminal_bad7 π p P T y f t hP.perm hS) le_rfl hv room
    fun o _ _ _ hfit hsaved ↦ JudgeCases.leaf_held7 o t hP hSur hfit hsaved

/-- **The terminal leaf of the parallel account** `account6 v room`, at every verify coefficient
`v ≥ 2¹²` and physical room. -/
theorem leaf_account6 (hP : Prepared π p P T y f t) (hS : Short.SparseLines π)
    (hSur : letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)
    {v : ℝ≥0∞} (hv : 2 ^ 12 ≤ v) (room : ℕ → ℕ) :
    ∀ (o : Output) (j : @Journal p.params) mo q s (ρ : SubState (U × Store p M)),
      (Parallel.Qrpm.account6 (M := M) π p P T y f t v room).valid j o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (Parallel.Qrpm.account6 (M := M) π p P T y f t v room).bound j q s ρ :=
  leaf6 π p P T y f t m₀ hP hS hSur hv room

end leanSphincs.QuantumGame.Qrpm.Book
