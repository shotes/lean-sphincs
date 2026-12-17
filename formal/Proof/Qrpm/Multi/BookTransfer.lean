module

public import Proof.Qrpm.Multi.Exempt
public import Proof.Qrpm.Multi.Guards
public import Proof.Qrpm.Multi.Journal
public import Proof.Qrpm.Parallel.Crossing

@[expose] public section

/-!
# The crossings of one user's scan into the joint short event

A stopped scan of user `u` at the request `m` reads, at every candidate `b`, the `k` row at its
one-block digest input, the `k'` row at the sampled middle rate and the `h` row at the sampled
capacity. Against the joint event `bookBad7ₙ … F t j' d` of the journals `j'` pushed at `u` by the
scan's page, read through **one** frozen register `F` of at most `2^119` rows per table:

* `card_filter_updK_live7_le`, `card_filter_updK'_live7_le`: a fresh live `k` or `k'` row read
  through the union lets at most `crossBound (NF + ND)` answers into any short hit event
  (the count of the whole forest, whatever the targets); a row masked by `F` lets none in.
* `crossK_live7`, `crossK'_live7`: hence the two capacity reads cross with at most
  `crossingFee = 2^-176` of the weight at actual grade `Tg ≤ 2^156`.
* `blocks_dinp`: the digest input of a candidate is the single block of its message digest input.
* `not_bad7ₙ_readH_guard`, `crossH_bad7ₙ`: the `h` read crosses with zero mass: the call's `k`
  and `k'` records are the union's (its input is off `F`, the guard keeps its middle rate off
  every frozen `k'` row), and its singleton tail is the digest input of a pair the pushed page
  visits, which hits no target of any user (`Exempt`).
* `crossings7ₙ`: `Trial.Crossings` of the global guards `Guards.first`, `Guards.second` with fees
  `2^-176, 2^-176, 0`, for every candidate list of a transcript off `F` and every disclosure vector.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.Xmss.Hybrid
  Finset
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge Spec Private Stopped StaticWave
  _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Core
  _root_.leanSphincs.QuantumGame.Qrpm.Live
  GraphSigner Security
open leanSphincs.QuantumGame.Qrpm.Event (size_or_le)
open scoped ENNReal Kronecker

/-! ## Counts of a fresh live capacity row -/

section counts

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {π : Equiv.Perm (X × Z)} {F : Hw X Z} {hit : List X → X → Prop}

theorem sizes_union_le {D : DbReg X Z} {NF ND : ℕ} (hF : dbGrade F ≤ NF)
    (hD : dbGrade D ≤ ND) :
    (union F D).h.size ≤ NF + ND ∧ (union F D).k.size ≤ NF + ND ∧
      (union F D).k'.size ≤ NF + ND := by
  simp only [dbGrade, max_le_iff] at hF hD
  exact ⟨(size_or_le F.1 D.1).trans (Nat.add_le_add hF.1 hD.1),
    (size_or_le F.2.1 D.2.1).trans (Nat.add_le_add hF.2.1 hD.2.1),
    (size_or_le F.2.2 D.2.2).trans (Nat.add_le_add hF.2.2 hD.2.2)⟩

open scoped Classical in
/-- **A fresh live `k` row read through the union**: outside a short hit event, at most
`crossBound (NF + ND)` answers enter it. -/
theorem card_filter_updK_live7_le (hπ : PermGood π 18) (hS : SparseLines π) {s : HwReg X Z M}
    (hs : s ∉ liveHit7 (M := M) π F hit) {x : X} (hx : s.1.2.1 x = none) {NF ND : ℕ}
    (hFg : dbGrade F ≤ NF) (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : Z ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈
        liveHit7 (M := M) π F hit) ≤ crossBound (NF + ND) := by
  refine (card_le_card (monotone_filter_right _ fun _ _ h ↦ h)).trans
    ((card_filter_union_updateK_le (P := (· ∈ HitBad7 π hit)) s.1 (x := x) hs).trans ?_)
  split_ifs with hW
  · obtain ⟨-, hk, hk'⟩ := sizes_union_le (F := F) hFg hDg
    have hUx : (union F s.1).k x = none := by
      change (F.2.1 x).or (s.1.2.1 x) = none
      rw [hW, hx]
      rfl
    exact (card_le_card fun b hb ↦ by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb).trans
      (card_hitBad7_updateK_le hπ hS hs hk hk' hUx)
  · exact Nat.zero_le _

open scoped Classical in
/-- **A fresh live `k'` row read through the union**: at most `crossBound (NF + ND)` answers. -/
theorem card_filter_updK'_live7_le (hπ : PermGood π 18) (hS : SparseLines π) {s : HwReg X Z M}
    (hs : s ∉ liveHit7 (M := M) π F hit) {x : X} (hx : s.1.2.2 x = none) {NF ND : ℕ}
    (hFg : dbGrade F ≤ NF) (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : Z ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈
        liveHit7 (M := M) π F hit) ≤ crossBound (NF + ND) := by
  refine (card_le_card (monotone_filter_right _ fun _ _ h ↦ h)).trans
    ((card_filter_union_updateK'_le (P := (· ∈ HitBad7 π hit)) s.1 (x := x) hs).trans ?_)
  split_ifs with hW
  · obtain ⟨hh, hk, hk'⟩ := sizes_union_le (F := F) hFg hDg
    have hUx : (union F s.1).k' x = none := by
      change (F.2.2 x).or (s.1.2.2 x) = none
      rw [hW, hx]
      rfl
    exact (card_le_card fun b hb ↦ by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb).trans
      (card_hitBad7_updateK'_le hπ hS hs hh hk hk' hUx)
  · exact Nat.zero_le _

end counts

/-- **The port fraction of the joint register**: with at most `2^119` frozen and `2^156` live rows
per table, `crossBound / 2^512 ≤ 2^-176`. -/
theorem crossBound_frac119 {ND : ℕ} (hND : ND ≤ 2 ^ 156) :
    (crossBound (2 ^ 119 + ND) : ℝ≥0∞) / Fintype.card KeccakCapacity ≤
      _root_.leanSphincs.QuantumGame.Parallel.Qrpm.crossingFee :=
  _root_.leanSphincs.QuantumGame.Parallel.Qrpm.frac_le_inv_pow
    (crossBound_mul_le_of (k := 157) (by omega) (by norm_num))

/-! ## The two capacity reads -/

section reads

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (X × Z)} {F : Hw X Z} (hit : List X → X → Prop)
  (m₀ : Finset S × M) {D : QReg} (p : Profile) (mat : @Mat p.params) (yr : @Round p.params → X)
  (f : JointKey)

/-- **The `k` read of a digest call crosses into a short hit event with mass at most `2^-176`**
of the weight, at actual grade `Tg ≤ 2^156`, through a frozen register of `2^119` rows. -/
theorem crossK_live7 (hπ : PermGood π 18) (hS : SparseLines π) (hF : dbGrade F ≤ 2 ^ 119)
    (s : X × Z) {Tg : ℕ} (hTg : Tg ≤ 2 ^ 156) :
    Trial.CrossK (A := D) m₀ π p mat yr f s Tg
      _root_.leanSphincs.QuantumGame.Parallel.Qrpm.crossingFee
      (liveHit7 (M := Finset S × M) π F hit) := by
  let _ := p.params
  intro σ hf hE hg
  refine (ScanTarget.tsum_diag_qK_le m₀ _ s.1
    {u | Fresh false s.1 u ∧ u ∉ liveHit7 (M := Finset S × M) π F hit ∧
      GraphRuntime.Staged.Pruning.grade π mat yr f u ≤ Tg} (crossBound (2 ^ 119 + Tg))
    (fun u hu ↦ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right (crossBound_frac119 hTg) zero_le)
  · have hx : u.1.2.1 s.1 = none := by
      have h := hu.1
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK_live7_le hπ hS hu.2.1 hx hF
      ((Room.live_le_grade p mat π yr f u).trans hu.2.2)
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

/-- **The `k'` read of a digest call crosses into a short hit event with mass at most
`2^-176`**, on guards inside the fresh `k'` cell, at actual grade `Tg ≤ 2^156`. -/
theorem crossK'_live7 (hπ : PermGood π 18) (hS : SparseLines π) (hF : dbGrade F ≤ 2 ^ 119)
    (G₁ : X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
    (hG : ∀ s r₁, G₁ s r₁ ⊆ {u | Fresh true (Trial.wv π s r₁).1 u}) (s : X × Z) {Tg : ℕ}
    (hTg : Tg ≤ 2 ^ 156) :
    Trial.CrossK' (A := D) m₀ π p mat yr f G₁ s Tg
      _root_.leanSphincs.QuantumGame.Parallel.Qrpm.crossingFee
      (liveHit7 (M := Finset S × M) π F hit) := by
  let _ := p.params
  intro r₁ σ hf hE hg
  refine (ScanTarget.tsum_diag_qK'_le m₀ _ (Trial.wv π s r₁).1
    {u | u ∈ G₁ s r₁ ∧ u ∉ liveHit7 (M := Finset S × M) π F hit ∧
      GraphRuntime.Staged.Pruning.grade π mat yr f u ≤ Tg} (crossBound (2 ^ 119 + Tg))
    (fun u hu ↦ hG s r₁ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right (crossBound_frac119 hTg) zero_le)
  · have hx : u.1.2.2 (Trial.wv π s r₁).1 = none := by
      have h := hG s r₁ hu.1
      simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK'_live7_le hπ hS hu.2.1 hx hF
      ((Room.live_le_grade p mat π yr f u).trans hu.2.2)
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

end reads

/-! ## The `h` read -/

section h

variable {p : Profile} {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey}

/-- **The digest input of a candidate is one block**: the single block is the call's input rate. -/
theorem blocks_dinp (m : Req) (b : Base) :
    blocks (Trial.dinp p P T y f m b).val = [(Trial.inState (Trial.dinp p P T y f m b)).1] := by
  let _ := p.params
  have hl : (blocks (Trial.dinp p P T y f m b).val).length = 1 := by
    rw [Book.dinp_val]
    exact Paths.length_blocks_hmsg _ _ _ _
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  have hh := Book.head_blocks_dinp (p := p) (P := P) (T := T) (y := y) (f := f) m b
  rw [ha] at hh ⊢
  simp only [List.head?_cons, Option.some.injEq] at hh
  rw [hh]

end h

section world

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (X × Z)} {p : Profile} {n : ℕ} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

/-- **One guarded `h` read of a candidate of user `u` keeps a basis state off `B7`**: the guard
records the call's `k` and `k'` answers, the call's input and its middle rate are off the frozen
register, the capacity is fresh, and the pair of the call is signed by `u`. -/
theorem not_bad7ₙ_readH_guard (hA : Function.Injective A) {F : Hw X Z}
    {sel : Fin n → @Qrom.Assembly.SelMem p.params}
    {signed : Fin n → Message → @Randomness p.params → Prop}
    {d : Fin n → Multiset (@ForsPrice.View p.params)} {u : Fin n} {m : Req} {b : Base}
    (hs : letI := p.params; signed u (decMessage m) (toRand b)) {s : X × Z}
    (hsb : s = Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)) (hFk : F.2.1 s.1 = none)
    {r₁ r₂ : Option Z × (Finset S × M)} (hFk' : F.2.2 (Trial.wv π s r₁).1 = none)
    {σ' σ : Live.State X Z S M} (hF : FreshH (Trial.cv π s r₁ r₂) σ) (h₁ : r₁.1.isSome)
    (hw₁ : σ.1.2.1 s.1 = r₁.1) (h₂ : r₂.1.isSome) (hw₂ : σ.1.2.2 (Trial.wv π s r₁).1 = r₂.1)
    (hE : σ ∉ bad7ₙ (M := Finset S × M) π p A T y F sel signed d)
    {upd : Finset S × M → Option X → Finset S × M} {r₃ : Option X × (Finset S × M)}
    (hk : readKrausH (Trial.cv π s r₁ r₂) upd r₃ σ' σ ≠ 0) :
    σ' ∉ bad7ₙ (M := Finset S × M) π p A T y F sel signed d := by
  let _ := p.params
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h₂
  obtain ⟨⟨th, tk⟩, tW, tm⟩ := σ'
  obtain ⟨D, W, mm⟩ := σ
  obtain ⟨-, hk', hh'⟩ := Qrom.Assembly.Trial.readKrausH_ne_zero hk
  change tk = D.2 at hk'
  subst hk'
  have hs2 : s.2 = 0 := by rw [hsb]; exact Trial.inState_snd _
  have hwv : Trial.wv π s r₁ = π (s.1, a) := by
    rw [Trial.wv, hs2, zero_add, ha]
    rfl
  have hcv : Trial.cv π s r₁ r₂ = (π (s.1, a)).2 + c := by
    rw [Trial.cv, hwv, hc]
    rfl
  have et : th = Function.update D.1 (Trial.cv π s r₁ r₂) (th (Trial.cv π s r₁ r₂)) := by
    funext x
    by_cases hx : x = Trial.cv π s r₁ r₂
    · subst hx
      rw [Function.update_self]
    · rw [Function.update_of_ne hx]
      exact hh' x hx
  have hUk : (union F D).k s.1 = some a := by
    change (F.2.1 s.1).or (D.2.1 s.1) = some a
    rw [hFk]
    exact hw₁.trans ha
  have hUk' : (union F D).k' (π (s.1, a)).1 = some c := by
    change (F.2.2 (π (s.1, a)).1).or (D.2.2 (π (s.1, a)).1) = some c
    rw [← hwv, hFk']
    exact hw₂.trans hc
  have hfree : D.1 ((π (s.1, a)).2 + c) = none := by
    rw [← hcv]
    exact hF.2
  have hx₀ : [s.1] = blocks (messageDigestInput (parOf p A T u) (dataOf p A T y u).root
      (decMessage m) (toRand b)) := by
    rw [hsb, ← blocks_dinp (p := p) (P := A u) (T := T u) (y := y u) (f := f) m b,
      Book.dinp_val]
    rfl
  rw [et, hcv]
  exact not_mem_bad7ₙ_readH hA hs hx₀ hE hUk hUk' hfree _

/-- **Zero crossing at the `h` read of a candidate of user `u`**, against `B7`, on any guard family
`W` whose states record the call's `k`, `k'` answers at a fresh capacity with the middle rate off
the frozen register. -/
theorem crossH_bad7ₙ (hA : Function.Injective A) {F : Hw X Z}
    {sel : Fin n → @Qrom.Assembly.SelMem p.params}
    {signed : Fin n → Message → @Randomness p.params → Prop}
    {d : Fin n → Multiset (@ForsPrice.View p.params)} {u : Fin n} {m : Req} {b : Base}
    (hs : letI := p.params; signed u (decMessage m) (toRand b)) {s : X × Z}
    (hsb : s = Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)) (hFk : F.2.1 s.1 = none)
    (m₀ : Finset S × M) {D : QReg}
    (W : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
      Set (Live.State X Z S M))
    (hW : ∀ r₁ r₂ σ, σ ∈ W s r₁ r₂ → F.2.2 (Trial.wv π s r₁).1 = none ∧
      FreshH (Trial.cv π s r₁ r₂) σ ∧ r₁.1.isSome ∧ σ.1.2.1 s.1 = r₁.1 ∧ r₂.1.isSome ∧
        σ.1.2.2 (Trial.wv π s r₁).1 = r₂.1)
    (mk : X × Z → M → Option X → M) (Tg : ℕ) :
    Trial.CrossH (A := D) m₀ π p (material p (A u) (T u)) (y u) f W s mk Tg 0
      (bad7ₙ (M := Finset S × M) π p A T y F sel signed d) := by
  intro r₁ r₂ g σ hG hE _
  rw [zero_mul, zero_mul]
  refine le_of_eq ((tsum_congr fun r₃ ↦ ?_).trans tsum_zero)
  have hS : QuerySupportedOn Prod.snd
      (W s r₁ r₂ ∩ (bad7ₙ (M := Finset S × M) π p A T y F sel signed d)ᶜ) σ.matrix :=
    fun a a' h ↦ ⟨⟨(hG a a' h).1, (hE a a' h).1⟩, ⟨(hG a a' h).2, (hE a a' h).2⟩⟩
  have hq := Trial.supp_qpost m₀ (_root_.Quantum.Xmss.Assembly.liftRead (S := S)
    (.readH (Trial.cv π s r₁ r₂) (mk ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) r₃
    (Q := W s r₁ r₂ ∩ (bad7ₙ (M := Finset S × M) π p A T y F sel signed d)ᶜ)
    (Q' := (bad7ₙ (M := Finset S × M) π p A T y F sel signed d)ᶜ)
    (fun t' s' hk hs' ↦ by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hW r₁ r₂ s' hs'.1
      exact not_bad7ₙ_readH_guard hA hs hsb hFk h0 h1 h2 h3 h4 h5 hs'.2
        (one_kronecker_ne_zero hk).2) hS
  have h0 : diagMass {a | a.2 ∈ bad7ₙ (M := Finset S × M) π p A T y F sel signed d}
      (Trial.qpost m₀ (_root_.Quantum.Xmss.Assembly.liftRead (S := S)
        (.readH (Trial.cv π s r₁ r₂) (mk ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂)))) σ
          r₃).matrix = 0 := by
    have he : {a : (Unit × D) × Live.State X Z S M |
        a.2 ∈ bad7ₙ (M := Finset S × M) π p A T y F sel signed d} ∩
        {a | a.2 ∈ (bad7ₙ (M := Finset S × M) π p A T y F sel signed d)ᶜ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha ↦ ha.2 ha.1
    rw [← Trial.diag_inter_of_supp Prod.snd _ _ hq, he, diagMass_empty]
  exact (congrArg (g _ * ·) h0).trans (mul_zero _)

/-- **All three reads of every candidate of a transcript of user `u`, against the joint event of
the journals pushed by its page.** The capacity reads cross with at most `2^-176` at grade
`Tg ≤ 2^156` through a frozen register of `2^119` rows; the `h` read is exempt. The register's
`k` rows miss the candidates and its `k'` rows lie in every global rate exclusion. -/
theorem crossings7ₙ (hA : Function.Injective A) (hπ : PermGood π 18) (hS : SparseLines π)
    {F : Hw X Z} (hFg : dbGrade F ≤ 2 ^ 119)
    (hF' : ∀ h x, x ∉ Guards.guardX π p A T y f t h → F.2.2 x = none)
    (m₀ : Finset S × M) {D : QReg} (us : GraphRuntime.Staged.Mark M) (u : Fin n) (m : Req)
    (w : Word) (j : Fin n → @Journal p.params) (tr : List (Base × HashOutput))
    (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hoff : ∀ b ∈ tr.map Prod.fst,
      F.2.1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none)
    {Tg : ℕ} (hTg : Tg ≤ 2 ^ 156) :
    Trial.Crossings (A := D) m₀ π (Guards.first (S := S) (M := M) π p A T y f t)
      (Guards.second π p A T y f t) (Trial.dinp p (A u) (T u) (y u) f m) us p
      (material p (A u) (T u)) (y u) f Tg (tr.map Prod.fst)
      _root_.leanSphincs.QuantumGame.Parallel.Qrpm.crossingFee
      _root_.leanSphincs.QuantumGame.Parallel.Qrpm.crossingFee 0
      (bookBad7ₙ (M := Finset S × M) π p A T y F t
        (letI := p.params; Shared.pushAt j u
          (DeployTrial.page π p (A u) (T u) (y u) f t m w tr)) d) := by
  let _ := p.params
  have hvis : ∀ b ∈ tr.map Prod.fst, Book.visited p
      (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr) u)
      (decMessage m) (toRand b) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ⟨_, Shared.mem_pushAt_pages.mpr (.inl ⟨rfl, rfl⟩), c, hc, rfl, rfl⟩
  constructor
  · exact fun _ _ _ _ _ _ h ↦ h.1.1
  · exact fun _ _ _ _ _ h ↦ h.1
  · exact fun _ _ ↦ crossK_live7 _ m₀ p _ _ f hπ hS hFg _ hTg
  · exact fun h _ _ ↦ crossK'_live7 _ m₀ p _ _ f hπ hS hFg
      (Trial.WG₁ (Guards.first (S := S) (M := M) π p A T y f t h)) (fun _ _ _ hσ ↦ hσ.1.1) _ hTg
  · exact fun h b hb ↦ crossH_bad7ₙ hA (hvis b hb) rfl (hoff b hb) m₀
      (Trial.WG₂ π (Guards.first (S := S) (M := M) π p A T y f t h)
        (Guards.second π p A T y f t h))
      (fun _ _ _ hσ ↦ ⟨hF' h _ hσ.1.2, hσ.1.1.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1,
        hσ.2.2.2.2.2⟩) _ Tg

end world

end leanSphincs.QuantumGame.Multi.Qrpm
