module

public import Proof.Qrpm.Assembly.RoomGrade
public import Proof.Qrpm.Assembly.LiveMass

@[expose] public section

/-!
# Room for the live projections

The live projections `Live.live_rate`, `Live.live_cap` charge the occupied rows of the register,
bounded through the actual grade (`occupancy`). Here the support is relaxed:

* `k_next_le`, `k'_next_le`: `Live.k_next`, `Live.k'_next` at any occupancy `n`.
* `occupancy_le`: actual grade at most `G` with `G + 2^76 ≤ n` puts at most `n` rates and `n`
  capacities in the register.
* `live_rate_at`, `live_cap_at`: support of grade at most any ceiling `G` costs `2^-k` whenever
  `(G + 2^76) 4 2^k ≤ 2^512`, resp. `(G + 2^76) 2^k ≤ 2^512` (`mul_card_inv_le`); the fixed
  ceilings below are its specializations.
* `live_rate_room`, `live_cap_room`: support of grade at most `2^72` (instead of
  `6 q + graphReads p`) keeps the constants `2^-433`, `2^-435` of `live_rate`, `live_cap`.
* `live_rate_wide`, `live_cap_wide`: support of grade at most `2^79` widens them to `2^-430`,
  `2^-432`; `live_amplitude_wide`: their amplitudes over all trials still sum below `2^-177`.
* `live_room`, `live_wide`: the internal reads `readK`, `readK'` of the projections keep the
  support of the actual grade on any register, raising it by at most one (`query_grade`), in the
  diagonal form the projections take.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open QuantumBridge Load Live _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Stopped

section generic

open scoped Classical

variable {X₀ Z₀ M S : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]

private theorem subset_filter {A : Type} [Fintype A] {p q : A → Prop}
    [DecidablePred q] (h : ∀ a, p a → q a) :
    @Finset.filter A p (fun _ ↦ Classical.propDecidable _) univ ⊆ univ.filter q := fun a ha ↦
  mem_filter.mpr ⟨mem_univ a, h a (mem_filter.mp ha).2⟩

/-- Live K to K' collision mass at any occupancy `n` of the rates. -/
theorem k_next_le (n : ℕ) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (g : Z₀ → X₀) (hg : ∀ y, #(univ.filter fun z ↦ g z = y) ≤ 4)
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(rates a.2) ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (g z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((n*4 : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK x u) (fun z m ↦ (some z,m)) false x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬Fresh true (g z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← rate_iff,
      rates_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((preimage_count g (rates a.2) 4 hg).trans
      (Nat.mul_le_mul_right _ (hn a h)))
    exact subset_filter fun z ↦ (rate_iff (g z) a.2).mpr

/-- Live K' to H collision mass at any occupancy `n` of the capacities. -/
theorem k'_next_le (n : ℕ) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (c : Z₀) {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(caps a.2) ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        (n : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK' x u) (fun z m ↦ (some z,m)) true x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬FreshH (c + z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← cap_iff,
      caps_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((translate_count c (caps a.2)).trans (hn a h))
    exact subset_filter fun z ↦ (cap_iff (c + z) a.2).mpr

end generic

section actual

open Spec Private StaticWave Paths Core Curves GraphRuntime.Staged.Pruning

variable (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
  (y : @Paths.Round p.params → X) (f : JointKey)

/-- **Occupancy at any grade**: grade at most `G` and `G + 2^76 ≤ n` give at most `n` rates and
`n` capacities. -/
theorem occupancy_le {N : Type} (s : HwReg X Z N) {G n : ℕ} (hG : G + 2^76 ≤ n)
    (hs : letI := p.params; grade π mat y f s ≤ G) : #(rates s) ≤ n ∧ #(caps s) ≤ n :=
  ⟨(rates_le s _ _ _).trans ((Nat.add_le_add hs (card_hwK'_le p mat π y f)).trans hG),
    (caps_le s _ _ _).trans ((Nat.add_le_add hs (card_hwH_le p mat π y f)).trans hG)⟩

/-- **A count against the capacity space**: `n 2^k ≤ 2^512` gives `n / |Z| ≤ 2^-k`. -/
theorem mul_card_inv_le {n k : ℕ} (h : n * 2^k ≤ 2^512) :
    (n : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat, ENNReal.le_inv_iff_mul_le, mul_right_comm]
  have h' : (n : ℝ≥0∞) * 2^k ≤ 2^512 := by exact_mod_cast h
  exact (mul_le_mul' h' le_rfl).trans_eq
    (ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))

/-- The fit `n 2^k ≤ 2^N` from `n ≤ 2^j`, `j + k ≤ N`. -/
theorem fits {n j k N : ℕ} (hn : n ≤ 2^j) (hjk : j + k ≤ N) : n * 2^k ≤ 2^N :=
  (Nat.mul_le_mul_right _ hn).trans ((pow_add 2 j k).symm.trans_le (Nat.pow_le_pow_right two_pos hjk))

variable {S M : Type} [Fintype M] [DecidableEq M] [Fintype S] [DecidableEq S]
  (m₀ : Finset S × M) (x : X) (u : (Finset S × M) → Option Z → Finset S × M)
  {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M))

/-- **`live_rate` at any ceiling**: actual grade at most `G` costs `2^-k` when
`(G + 2^76) 4 2^k ≤ 2^512`. -/
theorem live_rate_at (G k : ℕ) (hk : (G + 2^76) * 4 * 2^k ≤ 2^512)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ G) (ht : Thin π)
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^k)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  (k_next_le (G + 2^76) m₀ x u (fun z ↦ (π (x,z)).1) (ht x) E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 le_rfl (hs a ha)).1)).trans
      (mul_le_mul_left (mul_card_inv_le hk) _)

/-- **`live_cap` at any ceiling**: actual grade at most `G` costs `2^-k` when
`(G + 2^76) 2^k ≤ 2^512`. -/
theorem live_cap_at (G k : ℕ) (hk : (G + 2^76) * 2^k ≤ 2^512) (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ G)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^k)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  (k'_next_le (G + 2^76) m₀ x u c E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 le_rfl (hs a ha)).2)).trans
      (mul_le_mul_left (mul_card_inv_le hk) _)

/-- `live_rate` under the relaxed support: actual grade at most `2^72`. -/
theorem live_rate_room
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72) (ht : Thin π)
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^433)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_rate_at p mat π y f m₀ x u E e ρ (2^72) 433 (fits (j := 79) (by norm_num) (by norm_num)) hs ht hf

/-- `live_cap` under the relaxed support: actual grade at most `2^72`. -/
theorem live_cap_room (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^435)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_cap_at p mat π y f m₀ x u E e ρ (2^72) 435 (fits (j := 77) (by norm_num) (by norm_num)) c hs hf

/-- `live_rate` widened: actual grade at most `2^79`, at most `2^-430`. -/
theorem live_rate_wide
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79) (ht : Thin π)
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^430)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_rate_at p mat π y f m₀ x u E e ρ (2^79) 430 (fits (j := 82) (by norm_num) (by norm_num)) hs ht hf

/-- `live_cap` widened: actual grade at most `2^79`, at most `2^-432`. -/
theorem live_cap_wide (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^432)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_cap_at p mat π y f m₀ x u E e ρ (2^79) 432 (fits (j := 80) (by norm_num) (by norm_num)) c hs hf

/-- The widened live projection costs over all trials, including failures, stay below
`2^-177`. -/
theorem live_amplitude_wide :
    ((p.limit * Stopped.limit p : ℕ) : ℝ≥0∞) *
      (((2 : ℝ≥0∞)^430)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ)) ≤ (2^177)⁻¹ := by
  have ht : p.limit * Stopped.limit p ≤ 2^37 := by cases p <;> decide
  rw [root_inv_pow' 215 430 rfl, root_inv_pow' 216 432 rfl]
  refine (mul_le_mul_left (Nat.cast_le.mpr ht) _).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  ennreal_num

/-- **The internal reads of the live projections on any register**: support of the actual grade
at most `t` gives `t + 1` on every branch of `readK`. -/
theorem live_readK_grade {t : ℕ} {B' : QReg}
    (ℓ : B' ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr (.readK x u)))) × E)
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK x u)))))
    {σ : Matrix (B' × HwReg X Z (Finset S × M)) (B' × HwReg X Z (Finset S × M)) ℂ}
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    ∀ a, (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E ℓ).branch r σ) a a ≠ 0 →
      letI := p.params; grade π mat y f a.2 ≤ t + 1 :=
  diag_of_supported (query_grade p mat π y f m₀ _ E ℓ r hs)

/-- The same for `readK'`. -/
theorem live_readK'_grade {t : ℕ} {B' : QReg}
    (ℓ : B' ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr (.readK' x u)))) × E)
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK' x u)))))
    {σ : Matrix (B' × HwReg X Z (Finset S × M)) (B' × HwReg X Z (Finset S × M)) ℂ}
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    ∀ a, (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E ℓ).branch r σ) a a ≠ 0 →
      letI := p.params; grade π mat y f a.2 ≤ t + 1 :=
  diag_of_supported (query_grade p mat π y f m₀ _ E ℓ r hs)

/-- **The relaxed support from a run**: `q ≤ 2^65` queries, the graph reads and `2^52` rows of
static key projection give the hypothesis of `live_rate_room`, `live_cap_room`. -/
theorem live_room {q t : ℕ} (hq : q ≤ 2^65) (ht : t ≤ 6 * q + GraphCost.graphReads p + 2^52)
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) ρ.matrix) :
    ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72 :=
  fun a ha ↦ (diag_of_supported hs a ha).trans (ht.trans (budget_room p hq))

/-- **A ceiling is monotone**: support of the actual grade at most `G` gives any `G' ≥ G`. -/
theorem live_mono {G G' : ℕ} (hG : G ≤ G')
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ G) :
    ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ G' :=
  fun a ha ↦ (hs a ha).trans hG

/-- The relaxed support gives the widened one. -/
theorem live_wide
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72) :
    ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79 :=
  live_mono p mat π y f ρ (by norm_num) hs

end actual

end leanSphincs.QuantumGame.Qrpm.Room
