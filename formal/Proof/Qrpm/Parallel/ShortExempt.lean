module

public import Proof.Qrpm.Parallel.ShortEvent
public import Proof.Qrpm.Assembly.ScanExempt

@[expose] public section

/-!
# The `h` read of a scanned digest call never enters the short event

The short analog of `Assembly/ScanExempt`. Uniqueness of **short** tails (`Good7`) against the
explicit singleton tail of a scanned digest call suffices: the call's one-block tail has length one,
carries no mixed structural target (`Book.mixed_dinp`) and is no coverage tail of the pushed journal
(`Book.pairTail_dinp`). So a fresh `h` read at its capacity keeps every state outside `bad7` off it,
at every value, and the crossing mass is zero (`Trial.CrossH` with `η = 0`, any grade).

* `not_mem_targetBad7_updateH_of_tail7`: generic, one exempt short tail at `c`;
* `not_keyBad7_updateH_of_tail7`: on the shadow union, both targets, any free `D.h c` update;
* `not_bad7_readH`, `crossH7_of_tail`, `crossH7_scan`, `crossH7_page_of`, `crossH7_page`: the
  `h` read under the book's actual (witnessed) second guard.
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge

/-! ## One exempt short tail -/

section Generic

variable {X Z Y : Type} [AddCommGroup X] [AddCommGroup Z] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {out : X → Y} {tgt : List X → Option Y}

/-- **One exempt short tail at `c` suffices**: in a short good database the only short tail of `c`
is `t0`, so a new `h` row at the free cell `c` yields no new short reach of a target. -/
theorem not_mem_targetBad7_updateH_of_tail7 {U : Dbs X Z} (hU : U ∉ TargetBad7 π out tgt) {c : Z}
    (hc : U.h c = none) {t0 : List X} (ht0 : Tail7 π U t0 c) (hs : tgt t0 = none) (v : X) :
    { U with h := Function.update U.h c (some v) } ∉ TargetBad7 π out tgt := by
  obtain ⟨hG, hT⟩ := not_mem_targetBad7_iff.1 hU
  refine not_mem_targetBad7_iff.2 ⟨(good7_update_h_iff _).2 hG, fun t y ht hr ↦ ?_⟩
  rcases (reaches_updateH_iff hc).1 hr.1 with hr' | ⟨xi, hi, -⟩
  · exact hT t y ht ⟨hr', hr.2⟩
  · obtain rfl := hG.tail7_unique ⟨hi.isTail, hr.2⟩ ht0
    rw [hs] at ht
    cases ht

end Generic

/-! ## The shadow union -/

section Keccak

open leanSphincs leanSphincs.QuantumGame.Qrpm Event ScanTarget
open _root_.Quantum.Qrom (Bits)

variable [Params] {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset Security.ForsPrice.View}

/-- **One exempt short tail at `c` keeps the union off both short targets** when a free `D.h c`
changes to any value (or is erased). A cell hardwired in `F` is invisible. -/
theorem not_keyBad7_updateH_of_tail7 {D : DbReg KeccakRate KeccakCapacity}
    (hD : ¬KeyBad7 π str cov d (union F D)) {c : KeccakCapacity} (hc : D.1 c = none)
    {t0 : List KeccakRate} (ht0 : Tail7 π (union F D) t0 c) (hs : str t0 = none)
    (hcv : cov t0 = false) (u : Option KeccakRate) :
    ¬KeyBad7 π str cov d (union F (Function.update D.1 c u, D.2.1, D.2.2)) := by
  cases hF : F.1 c with
  | some w =>
    rw [union_updateH_of_hw F hF]
    exact hD
  | none =>
    cases u with
    | none =>
      rw [Function.update_eq_self_iff.2 hc.symm]
      exact hD
    | some v =>
      have hUc : (union F D).h c = none := by
        show (F.1 c).or (D.1 c) = none
        rw [hF, hc]
        rfl
      rw [union_updateH F hF]
      rintro (hb | hb)
      · exact not_mem_targetBad7_updateH_of_tail7 (fun h ↦ hD (.inl h)) hUc ht0 hs v hb
      · exact not_mem_targetBad7_updateH_of_tail7 (fun h ↦ hD (.inr h)) hUc ht0
          (by simp [covTgtC, hcv]) v hb

end Keccak

end Quantum.Sponge.Short

/-! ## The `h` read of a scanned digest call -/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Sponge.Short
open GraphRuntime.Staged.Pruning (Store)
open scoped ENNReal Kronecker Classical

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

/-- **One `h` read at a fresh cell with an exempt witnessed singleton tail keeps a basis state off
the short event.** -/
theorem not_bad7_readH {j : @Journal p.params} (d : Multiset (@Security.ForsPrice.View p.params))
    {s : X × Z} (hs2 : s.2 = 0)
    (hstr : letI := p.params; MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
        [s.1] = none)
    (hcov : letI := p.params;
      Event.pairTail (material p P T).P (data p P T y).root (visited p j) [s.1] = false)
    {r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M)} {σ' σ : Store p M}
    (hF : FreshH (Trial.cv π s r₁ r₂) σ) (hW : σ ∈ TailWit π p P T y f t s r₁ r₂)
    (hE : σ ∉ bad7 (M := M) π p P T y f t j d)
    {upd : Finset (@Joint.Coord p.params) × M → Option X → Finset (@Joint.Coord p.params) × M}
    {r₃ : Option X × (Finset (@Joint.Coord p.params) × M)}
    (hk : readKrausH (Trial.cv π s r₁ r₂) upd r₃ σ' σ ≠ 0) :
    σ' ∉ bad7 (M := M) π p P T y f t j d := by
  let _ := p.params
  obtain ⟨⟨th, tk⟩, tW, tm⟩ := σ'
  obtain ⟨D, W, m⟩ := σ
  obtain ⟨-, hk', hh'⟩ := Qrom.Assembly.Trial.readKrausH_ne_zero hk
  change tk = D.2 at hk'
  subst hk'
  have et : th = Function.update D.1 (Trial.cv π s r₁ r₂) (th (Trial.cv π s r₁ r₂)) := by
    funext x
    by_cases hx : x = Trial.cv π s r₁ r₂
    · subst hx
      rw [Function.update_self]
    · rw [Function.update_of_ne hx]
      exact hh' x hx
  obtain ⟨hk1, hk1'⟩ := hW
  have ht0 : IsTail π (union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D)
      [s.1] (Trial.cv π s r₁ r₂) := by
    have h := IsTail.snoc (π := π) (t := []) (zp := 0) IsTail.nil hk1
      (show π (s.1, 0 + r₁.1.getD 0) = ((Trial.wv π s r₁).1, (Trial.wv π s r₁).2) by
        rw [Trial.wv, ← hs2]) hk1'
    rw [List.nil_append] at h
    exact h
  rw [et]
  exact not_keyBad7_updateH_of_tail7 hE hF.2 ⟨ht0, by simp⟩ hstr hcov _

/-- **Zero crossing at the `h` read of a call with an exempt singleton tail**, against the short
event. -/
theorem crossH7_of_tail (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    {j : @Journal p.params} (d : Multiset (@Security.ForsPrice.View p.params)) {s : X × Z}
    (hs2 : s.2 = 0)
    (hstr : letI := p.params; MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
        [s.1] = none)
    (hcov : letI := p.params;
      Event.pairTail (material p P T).P (data p P T y).root (visited p j) [s.1] = false)
    (G₂ : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Option Z × (Finset (@Joint.Coord p.params) × M) → Set (Store p M))
    (hF : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {σ | FreshH (Trial.cv π s r₁ r₂) σ})
    (hW : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ TailWit π p P T y f t s r₁ r₂)
    (u : X × Z → M → Option X → M) (n : ℕ) :
    Trial.CrossH (A := A) m₀ π p (material p P T) y f G₂ s u n 0
      (bad7 (M := M) π p P T y f t j d) := by
  intro r₁ r₂ g σ hG hE _
  rw [zero_mul, zero_mul]
  refine le_of_eq ((tsum_congr fun r₃ ↦ ?_).trans tsum_zero)
  have hS : QuerySupportedOn Prod.snd (G₂ s r₁ r₂ ∩ (bad7 (M := M) π p P T y f t j d)ᶜ)
      σ.matrix :=
    fun a a' h ↦ ⟨⟨(hG a a' h).1, (hE a a' h).1⟩, ⟨(hG a a' h).2, (hE a a' h).2⟩⟩
  have hq := Trial.supp_qpost m₀ (liftRead (S := @Joint.Coord p.params)
    (.readH (Trial.cv π s r₁ r₂) (u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) r₃
    (Q := G₂ s r₁ r₂ ∩ (bad7 (M := M) π p P T y f t j d)ᶜ)
    (Q' := (bad7 (M := M) π p P T y f t j d)ᶜ)
    (fun t' s' hk hs ↦ not_bad7_readH d hs2 hstr hcov (hF r₁ r₂ hs.1) (hW r₁ r₂ hs.1) hs.2
      (one_kronecker_ne_zero hk).2) hS
  have h0 : diagMass {a | a.2 ∈ bad7 (M := M) π p P T y f t j d}
      (Trial.qpost m₀ (liftRead (S := @Joint.Coord p.params)
        (.readH (Trial.cv π s r₁ r₂) (u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) σ r₃).matrix =
        0 := by
    have he : {a : (Unit × A) × Store p M | a.2 ∈ bad7 (M := M) π p P T y f t j d} ∩
        {a | a.2 ∈ (bad7 (M := M) π p P T y f t j d)ᶜ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha ↦ ha.2 ha.1
    rw [← Trial.diag_inter_of_supp Prod.snd _ _ hq, he, diagMass_empty]
  exact (congrArg (g _ * ·) h0).trans (mul_zero _)

/-- **Zero crossing at the `h` read of a scanned digest call** of a page `r` pushed on the journal,
against the short event `bad7 … (j.push r) d` for every disclosure `d`. -/
theorem crossH7_scan (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    {j : @Journal p.params} {r : @Page p.params} {b : Base}
    (hb : letI := p.params; b ∈ r.scan.map Prod.fst) {s : X × Z}
    (hs : letI := p.params; s = Trial.inState (Trial.dinp p P T y f r.msg b))
    (d : Multiset (@Security.ForsPrice.View p.params))
    (G₂ : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Option Z × (Finset (@Joint.Coord p.params) × M) → Set (Store p M))
    (hF : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {σ | FreshH (Trial.cv π s r₁ r₂) σ})
    (hW : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ TailWit π p P T y f t s r₁ r₂)
    (u : X × Z → M → Option X → M) (n : ℕ) :
    Trial.CrossH (A := A) m₀ π p (material p P T) y f G₂ s u n 0
      (bad7 (M := M) π p P T y f t (@Journal.push p.params j r) d) := by
  subst hs
  exact crossH7_of_tail m₀ d (Trial.inState_snd _) (mixed_dinp _ _ _) (pairTail_dinp hb) G₂ hF hW
    u n

/-- **Zero crossing at the `h` read of a scanned digest call, under the actual guard of the
book**: any guard family `W` inside the second guard `G₂ … h` with the live `k`, `k'` records at
the measured (present) answers. -/
theorem crossH7_page_of (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    {j : @Journal p.params} {r : @Page p.params} {b : Base}
    (hb : letI := p.params; b ∈ r.scan.map Prod.fst) {s : X × Z}
    (hs : letI := p.params; s = Trial.inState (Trial.dinp p P T y f r.msg b))
    (hk : letI := p.params; (frozen (material p P T) π y f).2.1 s.1 = none)
    (d : Multiset (@Security.ForsPrice.View p.params)) (h : Hist)
    (W : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Option Z × (Finset (@Joint.Coord p.params) × M) → Set (Store p M))
    (hW : ∀ r₁ r₂ σ, σ ∈ W s r₁ r₂ → σ ∈ G₂ π p P T y f t h s r₁ r₂ ∧ r₁.1.isSome ∧
      σ.1.2.1 s.1 = r₁.1 ∧ r₂.1.isSome ∧ σ.1.2.2 (Trial.wv π s r₁).1 = r₂.1)
    (u : X × Z → M → Option X → M) (n : ℕ) :
    Trial.CrossH (A := A) m₀ π p (material p P T) y f W s u n 0
      (bad7 (M := M) π p P T y f t (@Journal.push p.params j r) d) := by
  have hs1 : letI := p.params; s.1 ∉ SkeletonMixed.trialRates (material p P T) y := by
    subst hs
    exact not_mem_trialRates_dinp _ _
  refine crossH7_scan m₀ hb hs d W (fun r₁ r₂ σ hσ ↦ (hW r₁ r₂ σ hσ).1.1.1) (fun r₁ r₂ σ hσ ↦ ?_) u n
  obtain ⟨hG, h₁, hw₁, h₂, hw₂⟩ := hW r₁ r₂ σ hσ
  exact tailWit_of_guard hk hs1 hG h₁ hw₁ h₂ hw₂

/-- **`crossH7_page`**: the same for the witnessed second guard `Trial.WG₂ π (G₁ … h) (G₂ … h)` of
the book. -/
theorem crossH7_page (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    {j : @Journal p.params} {r : @Page p.params} {b : Base}
    (hb : letI := p.params; b ∈ r.scan.map Prod.fst) {s : X × Z}
    (hs : letI := p.params; s = Trial.inState (Trial.dinp p P T y f r.msg b))
    (hk : letI := p.params; (frozen (material p P T) π y f).2.1 s.1 = none)
    (d : Multiset (@Security.ForsPrice.View p.params)) (h : Hist)
    (u : X × Z → M → Option X → M) (n : ℕ) :
    Trial.CrossH (A := A) m₀ π p (material p P T) y f
      (Trial.WG₂ π (G₁ (S := @Joint.Coord p.params) (M := M) π p P T y f t h)
        (G₂ π p P T y f t h))
      s u n 0 (bad7 (M := M) π p P T y f t (@Journal.push p.params j r) d) :=
  crossH7_page_of m₀ hb hs hk d h
    (Trial.WG₂ π (G₁ (S := @Joint.Coord p.params) (M := M) π p P T y f t h) (G₂ π p P T y f t h))
    (fun _ _ _ hσ ↦ ⟨hσ.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2⟩) u n

end leanSphincs.QuantumGame.Qrpm.Book

end
