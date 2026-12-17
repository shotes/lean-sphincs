module

public import Proof.Qrpm.Assembly.BookFinish
public import Proof.Qrpm.Assembly.BookRepeat
public import Proof.Qrpm.Assembly.BookCharge

@[expose] public section

/-!
# A repeated request

A request `m` already in the memo (`mo m = some w`) was served by a page `r` of the journal
(`Fits.used`). Its scan is repeated by the actual calls on the saved page (`scan_repeat_book`): the
transcript is `r.scan` on every branch, the weight and the shadow masses are kept, and the tail
(`finish_bound`) ends with the same response `reply r`, the journal unchanged.

* `bound_le_succ`: the bound does not decrease with one more remaining signature.
* `repeat_request`: **the bound through a repeated request**.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M) (m : Req) {A E : QReg} (e : A ≃ U × E)
  {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
  (B : @Journal p.params → Multiset (@ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

local notation "I₀" => ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀)
local notation "Ac" => account (M := M) π p P T y f t
local notation "Aw" => accountWith (M := M) π p P T y f t B price v C room

/-- **One more remaining signature does not decrease the bound** of `accountWith`. -/
theorem bound_le_succWith (hB : Laws (M := M) π p P T y t B)
    (hprice : Base.Domination.Monotone' price) (j : @Journal p.params) (q s : ℕ) {B' : QReg}
    (σ : SubState (B' × Store p M)) :
    (Aw).bound j q s σ ≤ (Aw).bound j q (s + 1) σ := by
  let _ := p.params
  refine reserve_mono ?_ (mul_le_mul' ?_ le_rfl) le_rfl le_rfl ?_
  · exact forecast_weaken fun d d' hd ↦ mass_subset _ σ (hB.mono j hd)
  · exact forecast_weaken hprice
  · exact add_le_add le_rfl (mul_le_mul' (by exact_mod_cast Nat.le_succ s) le_rfl)

/-- **One more remaining signature does not decrease the bound.** -/
theorem bound_le_succ (j : @Journal p.params) (q s : ℕ) {B : QReg} (σ : SubState (B × Store p M)) :
    (Ac).bound j q s σ ≤ (Ac).bound j q (s + 1) σ :=
  letI := p.params
  bound_le_succWith π p P T y f t _ _ _ _ _ (laws_bad π p P T y f t) price_mono j q s σ

/-- **The bound through a repeated request** of `accountWith`: a request already in the memo
repeats the scan of
its page by the actual calls and ends with the same reply, the journal unchanged. -/
theorem repeat_requestWith (hB : Laws (M := M) π p P T y t B)
    (hprice : Base.Domination.Monotone' price) {j : @Journal p.params} {l : Log} {mo : Memo}
    {q s : ℕ}
    {ρ : SubState (A × Store p M)} {w : Word} (hp : Prepared π p P T y f t)
    (hv : ValidAt π p P T y f t C (room q) j l mo (s + 1) ρ) (hm : mo m = some w)
    (hF : ∀ r, Payoff (F r))
    (hcont : ∀ r j σ,
      ValidAt π p P T y f t C (room q) j (l ++ [(m,r)]) mo s (A := QReg.of (U × E)) σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (Aw).bound (A := QReg.of (U × E)) j q s σ) :
    (∑' r, F r ((Cut.request (Pruning.oracle p m₀) (Pruning.world p T y f)
      (Pruning.issue π p P T us) m E e w).post ρ r)) ^ (2⁻¹ : ℝ) ≤ (Aw).bound j q (s + 1) ρ := by
  let _ := p.params
  obtain ⟨hfits, L, hsav, ⟨hl, n, hn, hgρ⟩, hS⟩ := hv
  obtain ⟨r, hr, hrm, hrw⟩ := hfits.used m w hm
  subst hrm hrw
  have hval := hfits.pages r hr
  have hpage := page_eq π p P T y f t r hval
  have hresp : responseR π p P T y f t r.scan = reply p P T y r := by
    rw [responseR_eq_reply π p P T y f t r.msg r.word r.scan, hpage]
  have hfit : Journal.Fits (valid π p P T y t) (reply p P T y) j
      (l ++ [(r.msg, responseR π p P T y f t r.scan)]) mo := by
    rw [hresp]
    exact hfits.reuse hr
  have hbatch : r.batch = issued π p P T y f t r.scan := by
    rw [← hpage]
    rfl
  have hb : ∀ g, g ∈ DeployTrial.push π p P T y f t j.batches r.scan ↔ g ∈ j.batches := by
    intro g
    have hnone : none ∈ j.batches := List.mem_append_right _ (List.mem_singleton_self none)
    rw [mem_push π p P T y f t (bs := j.batches) hnone r.scan g]
    refine ⟨fun h ↦ h.elim id fun e ↦ ?_, Or.inl⟩
    rw [e, ← hbatch]
    exact List.mem_append_left _ (List.mem_map_of_mem hr)
  have hl' : L.length + s * limit p ≤ 2^37 := le_trans (by
    rw [Nat.succ_mul]; omega) hl
  rw [Trial.request_eq π p P T y f us m₀ r.msg r.word e hF ρ]
  refine scanSum_reserveB (π := π) (P := P) (T := T) (y := y) (f := f) (t := t) (m₀ := m₀) us r.msg
    r.word e false F (B j) (fun d _ _ e hs ↦ (hB.blind j d).db e hs) j.seen (s + 1)
    ((Aw).rate j (s + 1)) ((Aw).verify + q)
    ((Aw).fixed + ((s + 1 : ℕ) : ℝ≥0∞) * (Aw).step) (fun σ hσ hgσ ↦ ?_) hS hgρ
  rw [Trial.scanCutoff_eq]
  refine scan_repeat_bookB π p P T y f t I₀ (us r.msg) hσ hsav hr hgσ
    (payoff_finish π p P T y f us m₀ r.msg e hF) (B j) (fun d _ _ e hs ↦ (hB.blind j d).db e hs)
    (fun τ hτ hgτ ↦ ?_)
  exact (finish_boundWith π p P T y f t us m₀ r.msg e B price v C room hB hp hF hn hcont hfit hb
    hsav
    hl' hτ hgτ).trans (bound_le_succWith π p P T y f t B price v C room hB hprice j q s τ)

/-- **The bound through a repeated request**. -/
theorem repeat_request {j : @Journal p.params} {l : Log} {mo : Memo} {q s : ℕ}
    {ρ : SubState (A × Store p M)} {w : Word} (hp : Prepared π p P T y f t)
    (hv : Valid π p P T y f t j l mo q (s + 1) ρ) (hm : mo m = some w)
    (hF : ∀ r, Payoff (F r))
    (hcont : ∀ r j σ, Valid π p P T y f t j (l ++ [(m,r)]) mo q s (A := QReg.of (U × E)) σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (Ac).bound (A := QReg.of (U × E)) j q s σ) :
    (∑' r, F r ((Cut.request (Pruning.oracle p m₀) (Pruning.world p T y f)
      (Pruning.issue π p P T us) m E e w).post ρ r)) ^ (2⁻¹ : ℝ) ≤ (Ac).bound j q (s + 1) ρ :=
  letI := p.params
  repeat_requestWith π p P T y f t us m₀ m e _ _ _ _ _ (laws_bad π p P T y f t) price_mono hp hv hm
    hF hcont

end leanSphincs.QuantumGame.Qrpm.Book
