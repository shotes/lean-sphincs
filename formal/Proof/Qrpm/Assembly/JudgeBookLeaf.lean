module

public import Proof.Qrpm.Assembly.JudgePaidBook
public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.RoomGrade

@[expose] public section

/-!
# The terminal leaf of the book account

`leaf_of_bound`: the `leaf` field of `AwardRules` with terminal effect
`paid … (fun _ ↦ keepMark) m₀` for an arbitrary account whose bank and rate dominate the forecasts
of a terminal event family `B h d` (monotone in `d`, upward closed slices, fresh bound `ε d` below
`N + 1` entries) and the rate `6 ε d`, with verify coefficient at least `2¹²` and fixed term at least
`2⁻⁴²`, from held leaves against `B h (seen h) ∪ contactJ`, the support of the invariants and grade
at most `t`, `t + 3 · 920 ≤ N`; by `paid_le_of` at every forecast extension and `reserve_avg`.
`leaf_of_held`: the instance at the book account.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial Judge Qrom.Assembly.JudgeLeaf
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal Kronecker

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)

omit [Fintype M] [DecidableEq M] in
theorem leafGoodD_mono {N : Type} {B B' : Set (HwReg X Z N)} (h : B ⊆ B')
    {Inv : Hw X Z × N → Prop} {I : HwReg X Z N → Prop} {α : Type} {W : Set α} {lh lk lk' : ℕ}
    {L : _root_.OracleSpec.QueryLog (spongeOSpec X Z)} {a : α}
    (hg : LeafGoodD B Inv I W lh lk lk' L a) : LeafGoodD B' Inv I W lh lk lk' L a := fun hw ↦
  let ⟨h1, h2, h3, h4⟩ := hg hw
  ⟨h1, h2, h3, fun he s hs hag ↦ h (h4 he s hs hag)⟩

theorem avg_mul_right' {E : Type} [Fintype E] (g : E → ℝ≥0∞) (w : ℝ≥0∞) :
    avg (fun e ↦ g e * w) = avg g * w := by
  simp only [mul_comm _ w]
  exact avg_mul w g

/-- **The terminal leaf of an account against a terminal event family.** -/
theorem leaf_of_bound {H : Type} (a : Cut.Account (QReg.of (Store p M)) H)
    (seen : H → Multiset (@Security.ForsPrice.View p.params))
    (B : H → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hmono : ∀ h {d d' : Multiset (@Security.ForsPrice.View p.params)}, d ≤ d' → B h d ⊆ B h d')
    (hup : ∀ h d W m, UpClosed (slice (B h d) W m))
    (ε : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) {N t : ℕ} (hεtop : ∀ d, ε d ≠ ⊤)
    (hε : ∀ h d W m, FreshBound (slice (B h d) W m) (N + 1) (ε d)) (htN : t + 3 * 920 ≤ N)
    (hbank : ∀ h s (ρ : SubState (U × Store p M)),
      Cut.predicted (B h) (seen h) s ρ ≤ a.bank h s ρ)
    (hrate : ∀ h s, Cut.forecast (fun d ↦ 6 * ε d) (seen h) s ≤ a.rate h s)
    (hverify : 2 ^ 12 ≤ a.verify) (hfixed : (2 ^ 42)⁻¹ ≤ a.fixed)
    (hlive : ∀ (o : Output) h mo q s (ρ : SubState (U × Store p M)), a.valid h o.2 mo q s ρ →
      ∃ (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
        (I : Store p M → Prop),
        (letI := p.params; Held (T := recSpec (@Paths.Joint.Coord p.params) M)
          (LeafGoodD (B h (seen h) ∪ contactJ (M := M) π p P T y f) Inv I Won 920 920 920)
          (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) []) ∧
        QuerySupportedOn (fun m : U × Store p M ↦ m.2)
          {s : Store p M | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
          (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
            compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix) ∧
        QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    ∀ (o : Output) h mo q s (ρ : SubState (U × Store p M)), a.valid h o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        a.bound h q s ρ := by
  have : Nonempty (@Security.ForsPrice.View p.params) :=
    letI := p.params; ⟨leanSphincs.Quantum.Fibers.outputKept default⟩
  intro o h mo q s ρ hv
  obtain ⟨Inv, I, hH, hs, hg⟩ := hlive o h mo q s ρ hv
  have hpaid : ∀ e : Fin s → @Security.ForsPrice.View p.params, letI := p.params;
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        Cut.reserve (Cut.mass (B h (seen h + (List.ofFn e : Multiset _))) ρ)
          (6 * ε (seen h + (List.ofFn e : Multiset _)) * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12)
          ((2 ^ 42)⁻¹) := by
    intro e
    have hH' : letI := p.params; Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (B h (seen h + (List.ofFn e : Multiset _)) ∪
          contactJ (M := M) π p P T y f) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] :=
      Held.mono (fun _ _ ↦ leafGoodD_mono (Set.union_subset_union_left _
        (hmono h (Multiset.le_add_right _ _)))) hH
    exact paid_le_of π p P T y f m₀ _ (hup h _) (hεtop _) (hε h _) htN Inv I o hH' ρ hs hg
  have havg := Cut.reserve_avg hpaid
  rw [avg_const, avg_const] at havg
  refine havg.trans (Cut.reserve_mono (hbank h s ρ) ?_ le_rfl ?_ ?_)
  · exact (avg_mul_right' _ _).le.trans (by gcongr; exact hrate h s)
  · exact hverify.trans le_self_add
  · exact hfixed.trans le_self_add

/-- **The terminal leaf of the book account.** -/
theorem leaf_of_held (hπ : PermGood π 18)
    (Inv : @Journal p.params → Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (I : @Journal p.params → List Trial.Call → Store p M → Prop)
    (hSur : letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)
    (hheld : (letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y) →
      letI := p.params; ∀ (o : Output) (j : @Journal p.params) mo q s (L : List Trial.Call)
      (ρ : SubState (U × Store p M)),
      Valid π p P T y f t j o.2 mo q s ρ → Saved π p P T y f j L →
      RoomFor π p P T y f q s L ρ → State π p P T y f t j.batches L ρ →
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (bad (M := M) π p P T y f t j j.seen ∪ contactJ (M := M) π p P T y f)
          (Inv j) (I j L) Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (hsupp : ∀ (o : Output) (j : @Journal p.params) mo q s (L : List Trial.Call)
      (ρ : SubState (U × Store p M)),
      (letI := p.params; Valid π p P T y f t j o.2 mo q s ρ ∧ Saved π p P T y f j L ∧
        RoomFor π p P T y f q s L ρ ∧ State π p P T y f t j.batches L ρ) →
      QuerySupportedOn (fun m : U × Store p M ↦ m.2)
        {s : Store p M | NoBotDb s.1 ∧ (Inv j s.2 ∧ I j L s)}
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
          compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix)) :
    ∀ (o : Output) (j : @Journal p.params) mo q s (ρ : SubState (U × Store p M)),
      (account (M := M) π p P T y f t).valid j o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (account (M := M) π p P T y f t).bound j q s ρ := by
  let := p.params
  refine leaf_of_bound π p P T y f m₀ (account (M := M) π p P T y f t) Journal.seen
    (bad (M := M) π p P T y f t) (fun _ _ _ h ↦ bad_mono h)
    (fun _ _ W m ↦ Shadow.upClosed_slice_shadowBad W m)
    (fun d ↦ Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) d) (N := 2 ^ 79 - 2) (t := 2 ^ 72)
    (fun d ↦ Event.qrpmRate_ne_top _ d) (fun _ _ W m ↦ ?_) (by norm_num)
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) le_rfl le_rfl ?_
  · rw [show (2 ^ 79 - 2 + 1 : ℕ) = 2 ^ 79 - 1 by norm_num]
    exact Shadow.freshBound_slice_shadowBad hπ (2 ^ 79 - 1) W m
  intro o j mo q s ρ hv
  obtain ⟨L, hsaved, hroom, hstate⟩ := ValidAt.live hv
  obtain ⟨n, hn, hgr⟩ := hroom.space
  refine ⟨Inv j, I j L, hheld hSur o j mo q s L ρ hv hsaved hroom hstate,
    hsupp o j mo q s L ρ ⟨hv, hsaved, hroom, hstate⟩, ?_⟩
  exact (Room.supported_live_grade p (material p P T) π y f hgr).imp fun a ha ↦
    le_trans (Set.mem_Iic.1 ha) (by omega)

end leanSphincs.QuantumGame.Qrpm.Book
