module

public import Proof.Qrpm.Assembly.TrialCross
public import Proof.Qrpm.Assembly.ScanTarget
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.TrialPublish
public import Proof.Qrom.Assembly.TrialDec
public import Proof.Qrpm.Assembly.BookGuard

@[expose] public section

/-!
# The `h` read of a scanned digest call never enters the ledger event

For a page `r` pushed on the journal `j`, a digest call of the scan of `r` at base `b` has the
one-block tail `[(inState (dinp … r.msg b)).1]`, which carries no mixed structural target
(`mixed_dinp`) and is no coverage tail of `j.push r` (`pairTail_dinp`: the page visits the pair).
If the guard `G₂` of the call keeps the `h` cell fresh and the shadow union holding the call's
`k` and `k'` records at the measured answers (`TailWit`), the `h` read keeps every state outside
the ledger event `bad … (j.push r) d` off it, at every value, so the crossing mass is zero
(`crossH_scan`, `Trial.CrossH` with `η = 0`, any `d`, any grade).

* `union_k_of_free`, `union_k_of_hw`, `union_k'_of_free`, `union_k'_of_hw`: the union cell from
  a free shadow cell and a live record, or from a shadow cell.
* `crossH_of_tail`: the same for any call input `s` with capacity `0` whose singleton tail is
  exempt.
* `crossH_page`, `crossH_page_of`: **under the actual second guard `G₂ … h` of the book** with
  the live `k`, `k'` records at the measured (present) answers, for any history `h`, given only
  that the frozen `k` row at the entering rate is empty. The `k'` cell is off the shadow rows by
  `guardX` (`startHw_k'_none`); the entering rate is off the static trial rates structurally
  (`not_mem_trialRates_dinp`), so `tailWit_of_guard` gives the tail.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open GraphRuntime.Staged.Pruning (Store)
open scoped ENNReal Kronecker Classical

/-! ## Union cells -/

section union

variable {W : Hw X Z} {D : DbReg X Z} {x : X} {a : Z}

theorem union_k_of_free (hW : W.2.1 x = none) (hD : D.2.1 x = some a) :
    (union W D).k x = some a := by
  show (W.2.1 x).or (D.2.1 x) = some a
  rw [hW, hD]
  rfl

theorem union_k_of_hw (hW : W.2.1 x = some a) : (union W D).k x = some a := by
  show (W.2.1 x).or (D.2.1 x) = some a
  rw [hW]
  rfl

theorem union_k'_of_free (hW : W.2.2 x = none) (hD : D.2.2 x = some a) :
    (union W D).k' x = some a := by
  show (W.2.2 x).or (D.2.2 x) = some a
  rw [hW, hD]
  rfl

theorem union_k'_of_hw (hW : W.2.2 x = some a) : (union W D).k' x = some a := by
  show (W.2.2 x).or (D.2.2 x) = some a
  rw [hW]
  rfl

end union

/-! ## The digest tail of a scanned call -/

/-- `H_msg` inputs determine their message and randomness. -/
theorem hmsg_inj [Params] {P P' : PublicParameter} {root root' : Digest} {m m' : Message}
    {R R' : Randomness} (h : messageDigestInput P root m R = messageDigestInput P' root' m' R') :
    m = m' ∧ R = R' := by
  unfold messageDigestInput framedMessage at h
  have lR := bytesBE_length hashBytes R
  have lR' := bytesBE_length hashBytes R'
  have lP := bytesLE_length hashBytes P
  have lP' := bytesLE_length hashBytes P'
  have lr := bytesLE_length hashBytes root
  have lr' := bytesLE_length hashBytes root'
  obtain ⟨h1, h2⟩ := List.append_inj h
    (by simp only [List.length_append, lR, lR', lP, lP', lr, lr'])
  obtain ⟨h3, -⟩ := List.append_inj h1 (by simp only [List.length_append, lR, lR', lP, lP'])
  obtain ⟨h4, -⟩ := List.append_inj h3 (by rw [lR, lR'])
  exact ⟨bytesLE_injective (List.append_cancel_left h2), bytesBE_injective h4⟩

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

theorem dinp_val_hmsg (m : Req) (b : Base) :
    letI := p.params
    (Trial.dinp p P T y f m b).val = messageDigestInput (material p P T).P
      (Trial.pdata p P T y f).root (decMessage m) (toRand b) := by
  let _ := p.params
  rfl

theorem head_blocks_dinp (m : Req) (b : Base) :
    (blocks (Trial.dinp p P T y f m b).val).head? =
      some (Trial.inState (Trial.dinp p P T y f m b)).1 := by
  have hin : Trial.inState (Trial.dinp p P T y f m b) =
      firstState Keccak.padFirst (Trial.dinp p P T y f m b).val := rfl
  rw [hin, firstState_eq, head_blocks]

/-- **A scanned digest tail has no mixed target.** -/
theorem mixed_dinp (sel : @Qrom.Assembly.SelMem p.params) (m : Req) (b : Base) :
    letI := p.params
    MixedTarget.mixed (material p P T) y sel [(Trial.inState (Trial.dinp p P T y f m b)).1] =
      none := by
  let _ := p.params
  refine MixedTarget.mixed_hmsg _ y sel (material p P T).P (Trial.pdata p P T y f).root
    (decMessage m) (toRand b) ?_ rfl
  rw [← dinp_val_hmsg, head_blocks_dinp]
  rfl

/-- **A scanned digest tail is no coverage tail of the pushed journal**: the page visits it. -/
theorem pairTail_dinp {j : @Journal p.params} {r : @Page p.params} {b : Base}
    (hb : letI := p.params; b ∈ r.scan.map Prod.fst) :
    letI := p.params
    Event.pairTail (material p P T).P (data p P T y).root (visited p (j.push r))
      [(Trial.inState (Trial.dinp p P T y f r.msg b)).1] = false := by
  let _ := p.params
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨m', R', e, hn⟩ := Event.pairTail_eq_true_iff.1 h
  have hh : (blocks (messageDigestInput (material p P T).P (data p P T y).root m' R')).head? =
      (blocks (Trial.dinp p P T y f r.msg b).val).head? := by
    rw [← e, head_blocks_dinp]
    rfl
  have e2 := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide)
    (by rw [length_hmsg]; omega) (by rw [dinp_val_hmsg, length_hmsg]; omega)
    (firstBlock_eq_of_head hh)).1
  rw [dinp_val_hmsg] at e2
  obtain ⟨rfl, rfl⟩ := hmsg_inj e2
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact hn ⟨r, List.mem_cons_self .., c, hc, rfl, rfl⟩

/-! ## The `h` read -/

variable (π p P T y f t) in
/-- **The tail witness of a digest call at `s`**: the shadow union holds the call's `k` and `k'`
records at the measured answers `r₁`, `r₂`. -/
def TailWit (s : X × Z) (r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M)) :
    Set (Store p M) :=
  letI := p.params
  {σ | (union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) σ.1).k s.1 =
      some (r₁.1.getD 0) ∧
    (union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) σ.1).k'
      (Trial.wv π s r₁).1 = some (r₂.1.getD 0)}

/-- **One `h` read at a fresh cell with an exempt witnessed tail keeps a basis state off the
ledger event.** -/
theorem not_bad_readH {j : @Journal p.params} (d : Multiset (@Security.ForsPrice.View p.params))
    {s : X × Z} (hs2 : s.2 = 0)
    (hstr : letI := p.params; MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
        [s.1] = none)
    (hcov : letI := p.params;
      Event.pairTail (material p P T).P (data p P T y).root (visited p j) [s.1] = false)
    {r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M)} {σ' σ : Store p M}
    (hF : FreshH (Trial.cv π s r₁ r₂) σ) (hW : σ ∈ TailWit π p P T y f t s r₁ r₂)
    (hE : σ ∉ bad (M := M) π p P T y f t j d)
    {upd : Finset (@Joint.Coord p.params) × M → Option X → Finset (@Joint.Coord p.params) × M}
    {r₃ : Option X × (Finset (@Joint.Coord p.params) × M)}
    (hk : readKrausH (Trial.cv π s r₁ r₂) upd r₃ σ' σ ≠ 0) :
    σ' ∉ bad (M := M) π p P T y f t j d := by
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
  exact ScanTarget.not_mem_shadowBad_updateH_of_tail hE hF.2 ht0 hstr hcov _ _ _

/-- **Zero crossing at the `h` read of a call with an exempt singleton tail.** -/
theorem crossH_of_tail (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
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
      (bad (M := M) π p P T y f t j d) := by
  intro r₁ r₂ g σ hG hE _
  rw [zero_mul, zero_mul]
  refine le_of_eq ((tsum_congr fun r₃ ↦ ?_).trans tsum_zero)
  have hS : QuerySupportedOn Prod.snd (G₂ s r₁ r₂ ∩ (bad (M := M) π p P T y f t j d)ᶜ)
      σ.matrix :=
    fun a a' h ↦ ⟨⟨(hG a a' h).1, (hE a a' h).1⟩, ⟨(hG a a' h).2, (hE a a' h).2⟩⟩
  have hq := Trial.supp_qpost m₀ (liftRead (S := @Joint.Coord p.params)
    (.readH (Trial.cv π s r₁ r₂) (u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) r₃
    (Q := G₂ s r₁ r₂ ∩ (bad (M := M) π p P T y f t j d)ᶜ)
    (Q' := (bad (M := M) π p P T y f t j d)ᶜ)
    (fun t' s' hk hs ↦ not_bad_readH d hs2 hstr hcov (hF r₁ r₂ hs.1) (hW r₁ r₂ hs.1) hs.2
      (one_kronecker_ne_zero hk).2) hS
  have h0 : diagMass {a | a.2 ∈ bad (M := M) π p P T y f t j d}
      (Trial.qpost m₀ (liftRead (S := @Joint.Coord p.params)
        (.readH (Trial.cv π s r₁ r₂) (u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) σ r₃).matrix =
        0 := by
    have he : {a : (Unit × A) × Store p M | a.2 ∈ bad (M := M) π p P T y f t j d} ∩
        {a | a.2 ∈ (bad (M := M) π p P T y f t j d)ᶜ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha ↦ ha.2 ha.1
    rw [← Trial.diag_inter_of_supp Prod.snd _ _ hq, he, diagMass_empty]
  exact (congrArg (g _ * ·) h0).trans (mul_zero _)

/-- **Zero crossing at the `h` read of a scanned digest call** of a page `r` pushed on the
journal, against the ledger event `bad … (j.push r) d` for every disclosure `d`, when the guard
`G₂` keeps the `h` cell fresh and witnesses the call's tail in the shadow union. -/
theorem crossH_scan (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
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
      (bad (M := M) π p P T y f t (@Journal.push p.params j r) d) := by
  subst hs
  exact crossH_of_tail m₀ d (Trial.inState_snd _) (mixed_dinp _ _ _) (pairTail_dinp hb) G₂ hF hW
    u n

/-! ## The actual guard of a page -/

/-- **A scanned digest call enters off the static trial rates**: a trial is a 66-byte input, a
digest input has 120 bytes, and their first blocks differ. -/
theorem not_mem_trialRates_dinp (m : Req) (b : Base) :
    letI := p.params
    (Trial.inState (Trial.dinp p P T y f m b)).1 ∉ SkeletonMixed.trialRates (material p P T) y := by
  let _ := p.params
  intro h
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
  have hh : (blocks (Qrom.Assembly.Commit.keyTrial (material p P T).P
      (GraphView.publicData (lab (material p P T) y)) q.1 q.2)).head? =
      (blocks (Trial.dinp p P T y f m b).val).head? := by
    rw [FixedTrial.head_blocks_keyTrial, head_blocks_dinp, hq]
  have e := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide)
    (by rw [FixedTrial.keyTrial_length66]; omega) (by rw [dinp_val_hmsg, length_hmsg]; omega)
    (firstBlock_eq_of_head hh)).1
  have := congrArg List.length e
  rw [FixedTrial.keyTrial_length66, dinp_val_hmsg, length_hmsg] at this
  omega

/-- The shadow `k` cell is empty off the frozen rows and the static trial rates. -/
theorem startHw_k_none {x : X}
    (hk : letI := p.params; (frozen (material p P T) π y f).2.1 x = none)
    (hx : letI := p.params; x ∉ SkeletonMixed.trialRates (material p P T) y) :
    letI := p.params
    (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1).2.1 x = none := by
  let _ := p.params
  change ((frozen (material p P T) π y f).2.1 x).or
    (if x ∈ SkeletonMixed.trialRates (material p P T) y then some (t.2.1 x) else none) = none
  rw [hk, ite_eq_right hx]
  rfl

/-- The shadow `k'` cell is empty off the `k'` sites of the guard. -/
theorem startHw_k'_none {h : Hist} {x : X} (hx : x ∉ guardX π p P T y f t h) :
    letI := p.params
    (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1).2.2 x = none := by
  let _ := p.params
  have hF : (frozen (material p P T) π y f).2.2 x = none := by
    by_contra hne
    obtain ⟨r, hr⟩ := (GraphRuntime.Staged.Joint.frozen_k'_isSome (material p P T) π y f x).1
      (Option.ne_none_iff_isSome.1 hne)
    exact hx (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)))
  have hT : x ∉ SkeletonMixed.trialXis (material p P T) y π t.2.1 :=
    fun h' ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
  change ((frozen (material p P T) π y f).2.2 x).or
    (if x ∈ SkeletonMixed.trialXis (material p P T) y π t.2.1 then some (t.2.2 x) else none) =
      none
  rw [hF, ite_eq_right hT]
  rfl

/-- **The guard with its witnesses holds the tail**: on the second guard of the book, with the
live `k` and `k'` records at the measured (present) answers, the shadow union holds the call's
tail, when the frozen `k` row at the entering rate is empty. -/
theorem tailWit_of_guard {h : Hist} {s : X × Z}
    (hk : letI := p.params; (frozen (material p P T) π y f).2.1 s.1 = none)
    (hs : letI := p.params; s.1 ∉ SkeletonMixed.trialRates (material p P T) y)
    {r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M)} {σ : Store p M}
    (hG : σ ∈ G₂ π p P T y f t h s r₁ r₂) (h₁ : r₁.1.isSome) (hw₁ : σ.1.2.1 s.1 = r₁.1)
    (h₂ : r₂.1.isSome) (hw₂ : σ.1.2.2 (Trial.wv π s r₁).1 = r₂.1) :
    σ ∈ TailWit π p P T y f t s r₁ r₂ := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h₂
  refine ⟨union_k_of_free (startHw_k_none hk hs) ?_, union_k'_of_free (startHw_k'_none hG.2) ?_⟩
  · rw [hw₁, ha]
    rfl
  · rw [hw₂, hc]
    rfl

/-- **Zero crossing at the `h` read of a scanned digest call, under the actual guard of the
book**: any guard family `W` inside the second guard `G₂ … h` with the live `k`, `k'` records at
the measured (present) answers. -/
theorem crossH_page_of (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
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
      (bad (M := M) π p P T y f t (@Journal.push p.params j r) d) := by
  have hs1 : letI := p.params; s.1 ∉ SkeletonMixed.trialRates (material p P T) y := by
    subst hs
    exact not_mem_trialRates_dinp _ _
  refine crossH_scan m₀ hb hs d W (fun r₁ r₂ σ hσ ↦ (hW r₁ r₂ σ hσ).1.1.1) (fun r₁ r₂ σ hσ ↦ ?_) u n
  obtain ⟨hG, h₁, hw₁, h₂, hw₂⟩ := hW r₁ r₂ σ hσ
  exact tailWit_of_guard hk hs1 hG h₁ hw₁ h₂ hw₂

/-- **`crossH_page`**: the same for the witnessed second guard `Trial.WG₂ π (G₁ … h) (G₂ … h)` of
the book. -/
theorem crossH_page (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    {j : @Journal p.params} {r : @Page p.params} {b : Base}
    (hb : letI := p.params; b ∈ r.scan.map Prod.fst) {s : X × Z}
    (hs : letI := p.params; s = Trial.inState (Trial.dinp p P T y f r.msg b))
    (hk : letI := p.params; (frozen (material p P T) π y f).2.1 s.1 = none)
    (d : Multiset (@Security.ForsPrice.View p.params)) (h : Hist)
    (u : X × Z → M → Option X → M) (n : ℕ) :
    Trial.CrossH (A := A) m₀ π p (material p P T) y f
      (Trial.WG₂ π (G₁ (S := @Joint.Coord p.params) (M := M) π p P T y f t h)
        (G₂ π p P T y f t h))
      s u n 0 (bad (M := M) π p P T y f t (@Journal.push p.params j r) d) :=
  crossH_page_of m₀ hb hs hk d h
    (Trial.WG₂ π (G₁ (S := @Joint.Coord p.params) (M := M) π p P T y f t h) (G₂ π p P T y f t h))
    (fun _ _ _ hσ ↦ ⟨hσ.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2⟩) u n

end leanSphincs.QuantumGame.Qrpm.Book

end
