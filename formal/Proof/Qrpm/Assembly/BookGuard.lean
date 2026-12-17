module

public import Proof.Qrpm.Assembly.BookCalls
public import Proof.Qrpm.Assembly.KeepTriple
public import Proof.Qrpm.Assembly.TrialScanG
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# The guards of the book's scans

The history `Hist = Finset X × Finset Z` accumulates the `k'` cells `(wv …).1` and the `h` cells
`cv …` of the calls (`upd`), from the cells of the saved page (`initialHist π L`). The guards miss:

* `G₁ h s r₁`: the sampled rate `(wv π s r₁).1` is fresh and not in `guardX h` — the frozen `k'`
  rows, the static trial `ξ`'s and the history (truncated to `∅` when over `2^38` cells, `cutH`);
* `G₂ h s r₁ r₂`: the capacity `cv π s r₁ r₂` is fresh and not in `guardZ h` — the frozen caps, the
  static trial caps and the history — and the rate `(wv π s r₁).1` is not in `guardX h`.

* `card_guardX`, `card_guardZ`: at most `2^77` sites for every history.
* `cutH_of_le`, `card_upd`: the truncation is the identity on histories of at most `2^38` cells,
  and every update adds at most one cell per field.
* `misses_at`: **the guards miss at most `2^-k` per read** (`Trial.Misses`) on every window, from
  `Thin π` and grade at most any ceiling `G` with `(G + 2^76 + 2^77) 4 2^k ≤ 2^512`
  (`Trial.bad_k'S_at`, `Trial.bad_hS_at`): the occupied rows and the `2^77` sites per set.
* `misses`: its specialization, `2^-400` at grade `≤ 2^72`.
* `g₃_good`: off the sites, the guarded call is the projected call `t₃ … true`;
  `g₃_zero`: on a site, the guarded call has the zero state.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.Cut GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Live Trial
open scoped Classical ENNReal

/-- The guard history: the `k'` cells and the `h` cells of the past calls. -/
abbrev Hist := Finset X × Finset Z

/-- An overfull history field is dropped. -/
noncomputable def cutH {α : Type} (A : Finset α) : Finset α := if A.card ≤ 2^38 then A else ∅

theorem cutH_of_le {α : Type} {A : Finset α} (h : A.card ≤ 2^38) : cutH A = A := ite_eq_left h

theorem card_cutH_le {α : Type} (A : Finset α) : (cutH A).card ≤ 2^38 := by
  unfold cutH
  split_ifs with h
  · exact h
  · simp

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- **The history update**: the call's `k'` cell and `h` cell. -/
def upd (π : Equiv.Perm (X × Z)) (h : Hist) (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M)) :
    Hist :=
  (insert (wv π s r₁).1 h.1, insert (cv π s r₁ r₂) h.2)

theorem card_upd (π : Equiv.Perm (X × Z)) (h : Hist) (s : X × Z)
    (r₁ r₂ : Option Z × (Finset S × M)) :
    (upd π h s r₁ r₂).1.card ≤ h.1.card + 1 ∧ (upd π h s r₁ r₂).2.card ≤ h.2.card + 1 :=
  ⟨Finset.card_insert_le _ _, Finset.card_insert_le _ _⟩

/-- **The initial history**: the `k'` cells and the `h` cells of the saved calls. -/
noncomputable def initialHist (π : Equiv.Perm (X × Z)) (L : List Trial.Call) : Hist :=
  ((Trial.pageReg π L).2.2, (Trial.pageReg π L).1)

theorem card_initialHist (π : Equiv.Perm (X × Z)) (L : List Trial.Call) :
    (initialHist π L).1.card ≤ L.length ∧ (initialHist π L).2.card ≤ L.length :=
  ⟨(List.toFinset_card_le _).trans (List.length_map _).le,
    (List.toFinset_card_le _).trans (List.length_map _).le⟩

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- The frozen `k'` rows. -/
noncomputable def frozenK' : Finset X :=
  letI := p.params
  Finset.univ.image fun r : Round ↦ (midAt (material p P T) π y f r).1

/-- The frozen `h` rows. -/
noncomputable def frozenH : Finset Z :=
  letI := p.params
  Finset.univ.image (capAt (material p P T) π y f)

/-- **The `k'` sites** of a history. -/
noncomputable def guardX (h : Hist) : Finset X :=
  letI := p.params
  frozenK' π p P T y f ∪ SkeletonMixed.trialXis (material p P T) y π t.2.1 ∪ cutH h.1

/-- **The `h` sites** of a history. -/
noncomputable def guardZ (h : Hist) : Finset Z :=
  letI := p.params
  frozenH π p P T y f ∪ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2 ∪ cutH h.2

/-- **The first guard**: the sampled rate is fresh and off the `k'` sites. -/
noncomputable def G₁ (h : Hist) (s : X × Z) (r₁ : Option Z × (Finset S × M)) : Set (Live.State X Z S M) :=
  missK (guardX π p P T y f t h) (wv π s r₁).1

/-- **The second guard**: the capacity is fresh and off the `h` sites, and the call's rate is off
the `k'` sites. -/
noncomputable def G₂ (h : Hist) (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M)) :
    Set (Live.State X Z S M) :=
  {a | a ∈ missH (guardZ π p P T y f t h) (cv π s r₁ r₂) ∧ (wv π s r₁).1 ∉ guardX π p P T y f t h}

/-- **The first guard keeps the call's `k'` rate fresh** (the `freshK'` field of
`Trial.Crossings`). -/
theorem freshK'_guard (h : Hist) (s : X × Z) (r₁ : Option Z × (Finset S × M)) :
    G₁ π p P T y f t h s r₁ ⊆ {a | Fresh true (wv π s r₁).1 a} :=
  fun _ ha ↦ ha.1

/-- **The second guard keeps the call's `h` cell fresh** (the `fresh` field of
`Trial.Crossings`). -/
theorem freshH_guard (h : Hist) (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M)) :
    G₂ π p P T y f t h s r₁ r₂ ⊆ {a | Stopped.FreshH (cv π s r₁ r₂) a} :=
  fun _ ha ↦ ha.1.1

/-! ## The number of sites -/

theorem card_trialXis_le :
    letI := p.params
    (SkeletonMixed.trialXis (material p P T) y π t.2.1).card ≤ 2^50 := by
  let _ := p.params
  exact Finset.card_image_le.trans (FixedTrial.card_trials_le (Qrom.Assembly.Commit.keyBound_profile_le p))

theorem card_trialCaps_le :
    letI := p.params
    (SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2).card ≤ 2^50 := by
  let _ := p.params
  exact Finset.card_image_le.trans (FixedTrial.card_trials_le (Qrom.Assembly.Commit.keyBound_profile_le p))

theorem card_guardX (h : Hist) : (guardX π p P T y f t h).card ≤ 2^77 := by
  let _ := p.params
  have h1 : (frozenK' π p P T y f).card ≤ 2^76 :=
    Finset.card_image_le.trans (Finset.card_univ.trans_le (round_count p))
  have h2 := card_trialXis_le π p P T y t
  have h3 := card_cutH_le h.1
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_right
    (Finset.card_union_le _ _) _).trans ?_)
  omega

theorem card_guardZ (h : Hist) : (guardZ π p P T y f t h).card ≤ 2^77 := by
  let _ := p.params
  have h1 : (frozenH π p P T y f).card ≤ 2^76 :=
    Finset.card_image_le.trans (Finset.card_univ.trans_le (round_count p))
  have h2 := card_trialCaps_le π p P T y t
  have h3 := card_cutH_le h.2
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_right
    (Finset.card_union_le _ _) _).trans ?_)
  omega

/-! ## Zero states -/

private theorem keep_zero_of {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {A : QReg}
    {G : Set (Live.State X Z S M)} {τ : SubState ((Unit × A) × Live.State X Z S M)}
    (hG : G = ∅) : (keep G τ).matrix = 0 := by
  subst hG
  rw [keep, join_eq]
  have : (retain {a : (Unit × A) × Live.State X Z S M | a.2 ∈ (∅ : Set _)} τ).matrix = 0 := by
    show MatrixMap.conj (setProj _) τ.matrix = 0
    have hp : setProj {a : (Unit × A) × Live.State X Z S M | a.2 ∈ (∅ : Set _)} = 0 := by
      ext i j
      simp [setProj, Matrix.diagonal_apply]
    rw [hp, MatrixMap.conj_apply]
    simp
  rw [this]
  rfl

private theorem keep_zero_in {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
    {A : QReg} {G : Set (Live.State X Z S M)}
    {τ : SubState ((Unit × A) × Live.State X Z S M)} (hτ : τ.matrix = 0) :
    (keep G τ).matrix = 0 := by
  rw [keep, join_eq]
  have : (retain {a : (Unit × A) × Live.State X Z S M | a.2 ∈ G} τ).matrix = 0 := by
    show MatrixMap.conj (setProj _) τ.matrix = 0
    rw [hτ, MatrixMap.conj_apply]
    simp
  rw [this]
  rfl

private theorem qpost_zero_in {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
    (m₀ : Finset S × M) {A : QReg} (c : HwRead X Z (Finset S × M)) (r : c.Result)
    {σ : SubState (A × Live.State X Z S M)} (hσ : σ.matrix = 0) :
    (qpost m₀ c σ r).matrix = 0 := by
  show (((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) A (rsplit c A)).post σ r).matrix = 0
  erw [DSubInstrument.matrix_post, hσ, map_zero]

private theorem matrix_zero_of_empty {B : QReg} {σ : SubState (B × Live.State X Z S M)}
    {G : Set (Live.State X Z S M)} (hG : G = ∅) (hσ : QuerySupportedOn Prod.snd G σ.matrix) :
    σ.matrix = 0 := by
  ext i j
  by_contra hne
  have := (hσ i j hne).1
  rw [hG] at this
  exact this

/-! ## The misses -/

/-- **The guards miss at most `2^-k` per read** on every window of digest inputs, from `Thin π`
and grade at most `G`, when the occupied rows and the sites fit: `(G + 2^76 + 2^77) 4 2^k ≤ 2^512`. -/
theorem misses_at (G k : ℕ) (hk : (G + 2^76 + 2^77) * 4 * 2^k ≤ 2^512) (m₀ : Finset S × M)
    {A : QReg} (inp : Base → GraphSigner.Input) (ht : Thin π) {Tg : ℕ} (hTg : Tg ≤ G)
    (bs : List Base) :
    Trial.Misses (A := A) m₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) inp p (material p P T) y f
      Tg bs ((2 : ℝ≥0∞)^k)⁻¹ ((2 : ℝ≥0∞)^k)⁻¹ := by
  have hk' : (G + 2^76 + 2^77) * 2^k ≤ 2^512 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num))) hk
  refine ⟨fun h b _ σ hσ hg ↦ ?_, fun h b _ r₁ σ hσ hg ↦ ?_⟩
  · exact bad_k'S_at m₀ π (guardX π p P T y f t h) p (material p P T) y f G (2^77) k hk
      (card_guardX π p P T y f t h) ht (inState (inp b)) (inState_snd _) hσ hg hTg
  · by_cases hx : (wv π (inState (inp b)) r₁).1 ∈ guardX π p P T y f t h
    · have e₁ : G₁ π p P T y f t h (inState (inp b)) r₁ = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        simp only [G₁, missK, Set.mem_ofPred_eq] at ha
        exact ha.2 hx
      have h0 := matrix_zero_of_empty e₁ hσ
      have hq (r₂ : Option Z × (Finset S × M)) :
          (qK' m₀ (wv π (inState (inp b)) r₁).1 σ r₂).matrix = 0 :=
        qpost_zero_in m₀ (liftRead (.readK' (wv π (inState (inp b)) r₁).1 keepR)) r₂ h0
      simp only [hq, diagMass_zero, tsum_zero]
      exact zero_le
    · have e₂ : ∀ r₂ : Option Z × (Finset S × M), G₂ π p P T y f t h (inState (inp b)) r₁ r₂ =
          missH (guardZ π p P T y f t h) (cv π (inState (inp b)) r₁ r₂) := fun r₂ ↦ by
        ext a
        simp only [G₂, Set.mem_ofPred_eq, and_iff_left hx]
      simp only [e₂]
      exact bad_hS_at m₀ π (guardZ π p P T y f t h) p (material p P T) y f G (2^77) k hk'
        (card_guardZ π p P T y f t h) (inState (inp b)) r₁ (hσ.imp fun _ ht ↦ ht.1) hg hTg

/-- **The guards miss at most `2^-400` per read** on every window of digest inputs, from `Thin π`
and grade at most `2^72`. -/
theorem misses (m₀ : Finset S × M) {A : QReg} (inp : Base → GraphSigner.Input) (ht : Thin π)
    {Tg : ℕ} (hTg : Tg ≤ 2^72) (bs : List Base) :
    Trial.Misses (A := A) m₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) inp p (material p P T) y f
      Tg bs ((2 : ℝ≥0∞)^400)⁻¹ ((2 : ℝ≥0∞)^400)⁻¹ :=
  misses_at π p P T y f t (2^72) 400
    (Room.fits (j := 80) (by norm_num) (by norm_num)) m₀ inp ht hTg bs

/-! ## The guarded call on and off the sites -/

section call

variable (m₀ : Finset S × M) {A : QReg} (h : Hist) (s : X × Z) (u : X × Z → M → Option X → M)
  (ρ : SubState (A × Live.State X Z S M))

/-- **Off the sites the guarded call is the projected call.** -/
theorem g₃_good (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M))
    (hx : (wv π s r₁).1 ∉ guardX π p P T y f t h) (hz : cv π s r₁ r₂ ∉ guardZ π p P T y f t h) :
    g₃ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s u ρ r₁ r₂ r₃ =
      t₃ m₀ π true s u ρ r₁ r₂ r₃ := by
  have e₁ : G₁ π p P T y f t h s r₁ = guard true {t | Fresh true (wv π s r₁).1 t} := by
    ext a
    simp only [G₁, missK, Trial.guard, Set.mem_ofPred_eq, ↓reduceIte, and_iff_left hx]
  have e₂ : G₂ π p P T y f t h s r₁ r₂ = guard true {t | Stopped.FreshH (cv π s r₁ r₂) t} := by
    ext a
    simp only [G₂, missH, Trial.guard, Set.mem_ofPred_eq, ↓reduceIte, and_iff_left hz,
      and_iff_left hx]
  unfold g₃ g₂ g₁ t₃ t₂ t₁
  rw [e₁, e₂]

/-- **On a site the guarded call has the zero state.** -/
theorem g₃_zero (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M))
    (hb : (wv π s r₁).1 ∈ guardX π p P T y f t h ∨ cv π s r₁ r₂ ∈ guardZ π p P T y f t h) :
    (g₃ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s u ρ r₁ r₂ r₃).matrix = 0 := by
  have hg₂ : (g₂ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s ρ r₁ r₂).matrix = 0 := by
    rcases hb with hx | hz
    · have e₁ : G₁ π p P T y f t h s r₁ = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        simp only [G₁, missK, Set.mem_ofPred_eq] at ha
        exact ha.2 hx
      exact keep_zero_in (qpost_zero_in m₀ _ _ (keep_zero_of e₁))
    · have e₂ : G₂ π p P T y f t h s r₁ r₂ = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        simp only [G₂, missH, Set.mem_ofPred_eq] at ha
        exact ha.1.2 hz
      exact keep_zero_of e₂
  unfold g₃
  rw [join_eq]
  have hq : (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂))
      (g₂ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s ρ r₁ r₂) r₃).matrix = 0 :=
    qpost_zero_in m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃ hg₂
  rw [hq]
  rfl

/-- The guarded call's state after the second read is supported on the second guard. -/
theorem supp_guard₂ (r₁ r₂ : Option Z × (Finset S × M)) :
    QuerySupportedOn Prod.snd (G₂ π p P T y f t h s r₁ r₂)
      (g₂ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s ρ r₁ r₂).matrix :=
  supp_g₂ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h) s ρ r₁ r₂

end call

end leanSphincs.QuantumGame.Qrpm.Book
