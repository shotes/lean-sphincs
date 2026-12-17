module

public import Proof.Qrpm.Assembly.TrialScan
public import Proof.Quantum.StaticWave.Triple

@[expose] public section

/-!
# The strong live projections, and the static sector through them

The live projections of a digest call (`Trial.t₁`, `Trial.t₂`) retain states whose sampled `k'`
cell `x'` and `h` cell `c` are fresh in the *compressed* database. Such a projection does not
commute with a decompressed static sector when `x'` or `c` is one of its cells. The **strong**
projections additionally require the sampled cells to miss given finite sets `Kx : Finset X`,
`Kh : Finset Z` (the static and frozen sites):
`{t | Fresh true x' t ∧ x' ∉ Kx}` and `{t | FreshH c t ∧ c ∉ Kh}` (`t₁S`, `t₂S`, `t₃S`, `trialS`,
`scanVS`, same shape `keep G (qK …)` as `Trial.t₁ …`).

* **Cost** (`k_next_miss`, `k'_next_miss`, `live_rate_miss`, `live_cap_miss`, `trialS_cut`,
  `scanS_cut`): with the register enlarged by the missed sites (`#Kx, #Kh ≤ 2^77`, e.g. `2^50`
  static and `2^76` frozen sites: `card_union_le_77`), the strong projections cost at most
  `2^-432` and `2^-434` in mass, i.e. `2^-216 + 2^-217 ≤ 2^-190` per digest call in amplitude
  (`strong_amplitude_le`), under `Thin π` and actual grade at most `2^72`. At any grade ceiling
  `G`, at most `K` missed sites and any column multiplier `c` (`k_next_miss_mul`), the costs are
  `2^-k` whenever `(G + 2^76 + K) 4 2^k ≤ 2^512`, resp. `(G + 2^76 + K) 2^k ≤ 2^512`
  (`live_rate_miss_at`, `live_cap_miss_at`, `bad_k'S_at`, `bad_hS_at`); the `2^72` statements are
  their specializations.
* **Ideal law** (`trialS_law`, `scanS_law`): as for the projected call.
* **The static sector** (`t₁S_ecut`, `t₂S_ecut`, `t₃S_ecut`, `trialS_ecut`, `scanVS_ecut`): for a
  registry `B` with `B.2.2 ⊆ Kx`, `B.1 ⊆ Kh` and any decompressed event `E` on `B`
  (`Triple.On B F`), every strong step commutes with `Sector.ecut E`; hence a substate in the
  sector (`Sector.ecut E ρ = ρ`, equivalently `DSupp E`) stays in it, and the continuation of the
  strong scan only ever sees sector states (`scanVS_of_fixed`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open Finset (card univ filter)
open scoped Kronecker ENNReal

/-! ## Counting with missed sites -/

section count

open scoped Classical

variable {X₀ Z₀ M S : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]
  [Nonempty X₀] [Nonempty Z₀]

/-- **Live `k → k'` collision mass with missed sites, any column multiplier**: a sampled rate
that is occupied or in `Kx`, when every rate has at most `c` preimages. -/
theorem k_next_miss_mul (c n : ℕ) (Kx : Finset X₀) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (g : Z₀ → X₀) (hg : ∀ y, (Finset.univ.filter fun z ↦ g z = y).card ≤ c)
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → (rates a.2).card ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬(Fresh true (g z) a.2 ∧ g z ∉ Kx)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        (((n + Kx.card) * c : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK x u) (fun z m ↦ (some z,m)) false x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬(Fresh true (g z) s ∧ g z ∉ Kx)}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    have hr := rates_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h
    have k1 : Fresh true (g z) t ↔ g z ∉ rates t := by rw [rate_iff, not_not]
    have k2 : Fresh true (g z) s ↔ g z ∉ rates s := by rw [rate_iff, not_not]
    simp only [Set.mem_ofPred_eq]
    rw [k1, k2, hr]
  · intro a h
    refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun z ↦ g z ∈ rates a.2 ∪ Kx)
      ?_) ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      rw [Finset.mem_union, rate_iff]
      tauto
    · refine (preimage_count g (rates a.2 ∪ Kx) c hg).trans ?_
      exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (hn a h) _))

/-- **Live `k → k'` collision mass with missed sites**: a sampled rate that is occupied or in
`Kx`. -/
theorem k_next_miss (n : ℕ) (Kx : Finset X₀) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (g : Z₀ → X₀) (hg : ∀ y, (Finset.univ.filter fun z ↦ g z = y).card ≤ 4)
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → (rates a.2).card ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬(Fresh true (g z) a.2 ∧ g z ∉ Kx)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        (((n + Kx.card) * 4 : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ρ.matrix.trace.re :=
  k_next_miss_mul 4 n Kx m₀ x u g hg E e ρ hf hn

/-- **Live `k' → h` collision mass with missed sites**: a sampled capacity that is occupied or in
`Kh`. -/
theorem k'_next_miss (n : ℕ) (Kh : Finset Z₀) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (c : Z₀) {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → (caps a.2).card ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬(FreshH (c + z) a.2 ∧ c + z ∉ Kh)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((n + Kh.card : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK' x u) (fun z m ↦ (some z,m)) true x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬(FreshH (c + z) s ∧ c + z ∉ Kh)}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    have hr := caps_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h
    have k1 : FreshH (c + z) t ↔ c + z ∉ caps t := by rw [cap_iff, not_not]
    have k2 : FreshH (c + z) s ↔ c + z ∉ caps s := by rw [cap_iff, not_not]
    simp only [Set.mem_ofPred_eq]
    rw [k1, k2, hr]
  · intro a h
    refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun z ↦ c + z ∈ caps a.2 ∪ Kh)
      ?_) ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      rw [Finset.mem_union, cap_iff]
      tauto
    · exact (translate_count c (caps a.2 ∪ Kh)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (hn a h) _))

end count

/-! ## The strong projections at grade `2^72` -/

section room

variable (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
  (y : @Paths.Round p.params → X) (f : JointKey)
  {S M : Type} [Fintype M] [DecidableEq M] [Fintype S] [DecidableEq S]
  (m₀ : Finset S × M) (x : X) (u : (Finset S × M) → Option Z → Finset S × M)
  {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M))

/-- Static sites (`2^50`) and frozen sites (`2^76`) are at most `2^77`. -/
theorem card_union_le_77 {T : Type} [DecidableEq T] {Ks Kf : Finset T} (hs : Ks.card ≤ 2^50)
    (hf : Kf.card ≤ 2^76) : (Ks ∪ Kf).card ≤ 2^77 :=
  (Finset.card_union_le _ _).trans ((Nat.add_le_add hs hf).trans (by norm_num))

/-- **`live_rate` with missed sites at any ceiling**: grade at most `G`, at most `K` missed rates,
costs `2^-k` when `(G + 2^76 + K) 4 2^k ≤ 2^512`. -/
theorem live_rate_miss_at (G K k : ℕ) (hk : (G + 2^76 + K) * 4 * 2^k ≤ 2^512) (Kx : Finset X)
    (hK : Kx.card ≤ K)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; GraphRuntime.Staged.Pruning.grade π mat y f a.2 ≤ G)
    (ht : Thin π) (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬(Fresh true (π (x,z)).1 a.2 ∧ (π (x,z)).1 ∉ Kx)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^k)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k_next_miss (G + 2^76) Kx m₀ x u (fun z ↦ (π (x,z)).1) (ht x) E e ρ hf
    (fun a ha ↦ (Room.occupancy_le p mat π y f a.2 le_rfl (hs a ha)).1)).trans ?_
  refine mul_le_mul_left (Room.mul_card_inv_le (le_trans ?_ hk)) _
  gcongr

/-- **`live_cap` with missed sites at any ceiling**: grade at most `G`, at most `K` missed
capacities, costs `2^-k` when `(G + 2^76 + K) 2^k ≤ 2^512`. -/
theorem live_cap_miss_at (G K k : ℕ) (hk : (G + 2^76 + K) * 2^k ≤ 2^512) (Kh : Finset Z)
    (hK : Kh.card ≤ K) (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; GraphRuntime.Staged.Pruning.grade π mat y f a.2 ≤ G)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬(Stopped.FreshH (c + z) a.2 ∧ c + z ∉ Kh)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^k)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k'_next_miss (G + 2^76) Kh m₀ x u c E e ρ hf
    (fun a ha ↦ (Room.occupancy_le p mat π y f a.2 le_rfl (hs a ha)).2)).trans ?_
  refine mul_le_mul_left (Room.mul_card_inv_le (le_trans ?_ hk)) _
  gcongr

/-- **`live_rate` with missed sites**: grade at most `2^72`, at most `2^77` missed rates. -/
theorem live_rate_miss (Kx : Finset X) (hK : Kx.card ≤ 2^77)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; GraphRuntime.Staged.Pruning.grade π mat y f a.2 ≤ 2^72)
    (ht : Thin π) (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬(Fresh true (π (x,z)).1 a.2 ∧ (π (x,z)).1 ∉ Kx)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^432)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_rate_miss_at p mat π y f m₀ x u E e ρ (2^72) (2^77) 432
    (Room.fits (j := 80) (by norm_num) (by norm_num)) Kx hK hs ht hf

/-- **`live_cap` with missed sites**: grade at most `2^72`, at most `2^77` missed capacities. -/
theorem live_cap_miss (Kh : Finset Z) (hK : Kh.card ≤ 2^77) (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; GraphRuntime.Staged.Pruning.grade π mat y f a.2 ≤ 2^72)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬(Stopped.FreshH (c + z) a.2 ∧ c + z ∉ Kh)}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^434)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re :=
  live_cap_miss_at p mat π y f m₀ x u E e ρ (2^72) (2^77) 434
    (Room.fits (j := 78) (by norm_num) (by norm_num)) Kh hK c hs hf

/-- **The strong projections cost at most `2^-190` per digest call in amplitude.** -/
theorem strong_amplitude_le :
    ((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^434)⁻¹ ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞)^190)⁻¹ := by
  rw [Curves.root_inv_pow' 216 432 rfl, Curves.root_inv_pow' 217 434 rfl]
  ennreal_num

end room

/-! ## The strong projected call -/

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z)) (Kx : Finset X) (Kh : Finset Z)

local notation "St" => Live.State X Z S M

/-- The strong `k'` cut: the sampled rate is fresh and misses `Kx`. -/
def missK (x : X) : Set St := {t | Fresh true x t ∧ x ∉ Kx}

/-- The strong `h` cut: the sampled capacity is fresh and misses `Kh`. -/
def missH (c : Z) : Set St := {t | Stopped.FreshH c t ∧ c ∉ Kh}

noncomputable def t₁S (pr : Bool) (s : X × Z) (ρ : SubState (A × St))
    (r₁ : Option Z × (Finset S × M)) : SubState (A × St) :=
  keep (guard pr (missK Kx (wv π s r₁).1)) (qK m₀ s.1 ρ r₁)

noncomputable def t₂S (pr : Bool) (s : X × Z) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) : SubState (A × St) :=
  keep (guard pr (missH Kh (cv π s r₁ r₂)))
    (qK' m₀ (wv π s r₁).1 (t₁S m₀ π Kx pr s ρ r₁) r₂)

noncomputable def t₃S (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (ρ : SubState (A × St)) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : SubState (A × St) :=
  join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) (t₂S m₀ π Kx Kh pr s ρ r₁ r₂) r₃)

/-- **One digest call with the strong projections** (`pr = true`); `pr = false` is the actual
call (`trialS_false`). -/
noncomputable def trialS (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₁, ∑' r₂, ∑' r₃, F (tout π s r₁ r₂ r₃) (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃)

theorem t₃S_false (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St)) (r₁ r₂ r₃) :
    t₃S m₀ π Kx Kh false s u ρ r₁ r₂ r₃ = t₃ m₀ π false s u ρ r₁ r₂ r₃ :=
  rfl

theorem trialS_false (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialS m₀ π Kx Kh false s u F ρ = trial m₀ π false s u F ρ :=
  rfl

/-! ### Payoffs and weights -/

/-- The strong value of the call after its `k` read. -/
noncomputable def afterKS (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (r₁ : Option Z × (Finset S × M))
    (σ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₂, afterK' m₀ π s u F r₁ r₂ (retain {a | a.2 ∈ guard pr (missH Kh (cv π s r₁ r₂))}
    (qK' m₀ (wv π s r₁).1 σ r₂))

theorem payoff_afterKS (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y))
    (r₁ : Option Z × (Finset S × M)) :
    Payoff (fun τ : SubState ((Unit × A) × St) ↦ afterKS m₀ π Kh pr s u F r₁ (join τ)) :=
  payoff_join (payoff_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR))
    (G := fun r₂ τ ↦ afterK' m₀ π s u F r₁ r₂
      (retain {a | a.2 ∈ guard pr (missH Kh (cv π s r₁ r₂))} τ))
    fun r₂ ↦ (payoff_afterK' m₀ π s u hF r₁ r₂).restrict _)

theorem payoff_trialS (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) :
    Payoff (trialS m₀ π Kx Kh pr s u F) :=
  payoff_qpost m₀ (liftRead (.readK s.1 keepR))
    (G := fun r₁ τ ↦ afterKS m₀ π Kh pr s u F r₁ (join (retain
      {a | a.2 ∈ guard pr (missK Kx (wv π s r₁).1)} τ)))
    fun r₁ ↦ (payoff_afterKS m₀ π Kh pr s u hF r₁).restrict _

theorem trialS_eq (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialS m₀ π Kx Kh pr s u F ρ = ∑' r₁, afterKS m₀ π Kh pr s u F r₁ (t₁S m₀ π Kx pr s ρ r₁) :=
  rfl

theorem tsum_wt_t₁S (pr : Bool) (s : X × Z) (ρ : SubState (A × St)) :
    ∑' r₁, wt (t₁S m₀ π Kx pr s ρ r₁) ≤ wt ρ :=
  (tsum_le_tsum fun r₁ ↦ wt_keep _ (qK m₀ s.1 ρ r₁)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) ρ)

theorem tsum_wt_t₂S (pr : Bool) (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    ∑' r₂, wt (t₂S m₀ π Kx Kh pr s ρ r₁ r₂) ≤ wt (t₁S m₀ π Kx pr s ρ r₁) :=
  (tsum_le_tsum fun r₂ ↦ wt_keep _ (qK' m₀ (wv π s r₁).1 (t₁S m₀ π Kx pr s ρ r₁) r₂)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) _)

theorem tsum_wt_t₃S (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) :
    ∑' r₃, wt (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) ≤ wt (t₂S m₀ π Kx Kh pr s ρ r₁ r₂) := by
  simp only [t₃S, wt_join]
  exact tsum_wt_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) _

/-- Root errors of the continuation on the reached states pass through a strong call. -/
theorem trialS_shift (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F G : HashOutput → SubState (A × St) → ℝ≥0∞} (c : ℝ≥0∞) {ρ : SubState (A × St)}
    (h : ∀ r₁ r₂ r₃, F (tout π s r₁ r₂ r₃) (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      G (tout π s r₁ r₂ r₃) (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) +
        c * wt (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ)) :
    trialS m₀ π Kx Kh pr s u F ρ ^ (2⁻¹ : ℝ) ≤
      trialS m₀ π Kx Kh pr s u G ρ ^ (2⁻¹ : ℝ) + c * wt ρ ^ (2⁻¹ : ℝ) :=
  shift_layer _ (tsum_wt_t₁S m₀ π Kx pr s ρ) _ _ c fun r₁ ↦
    shift_layer _ (tsum_wt_t₂S m₀ π Kx Kh pr s ρ r₁) _ _ c fun r₂ ↦
      shift_layer _ (tsum_wt_t₃S m₀ π Kx Kh pr s u ρ r₁ r₂) _ _ c fun r₃ ↦ h r₁ r₂ r₃

/-! ### Supports -/

theorem supp_t₁S (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} (t₁S m₀ π Kx true s ρ r₁).matrix :=
  (supp_join (supp_retain_self Prod.snd _ _)).imp fun _ h ↦ h.1

theorem supp_t₂S (s : X × Z) (ρ : SubState (A × St)) (r₁ r₂ : Option Z × (Finset S × M)) :
    QuerySupportedOn Prod.snd {t | Stopped.FreshH (cv π s r₁ r₂) t}
      (t₂S m₀ π Kx Kh true s ρ r₁ r₂).matrix :=
  (supp_join (supp_retain_self Prod.snd _ _)).imp fun _ h ↦ h.1

/-! ### The cost of the strong projections -/

section cut

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- **The bad mass of the strong `k'` projection at any ceiling**: grade at most `G` and at most
`K` missed rates cost `2^-k` of the weight when `(G + 2^76 + K) 4 2^k ≤ 2^512`. -/
theorem bad_k'S_at (G K k : ℕ) (hk : (G + 2^76 + K) * 4 * 2^k ≤ 2^512) (hK : Kx.card ≤ K)
    (ht : Thin π) (s : X × Z) (hs0 : s.2 = 0)
    {ρ : SubState (A × St)} (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix)
    {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T ≤ G) :
    ∑' r₁ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ missK Kx (wv π s r₁).1}ᶜ (qK m₀ s.1 ρ r₁).matrix ≤
      ((2 : ℝ≥0∞)^k)⁻¹ * wt ρ := by
  let _ := p.params
  have h0 (w : Finset S × M) :
      diagMass {a | a.2 ∈ missK Kx (wv π s (none, w)).1}ᶜ (qK m₀ s.1 ρ (none, w)).matrix = 0 := by
    rw [show (qK m₀ s.1 ρ (none, w)).matrix = 0 from none_readK m₀ w hρ, diagMass_zero]
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  have hl := live_rate_miss_at p mat π y f m₀ s.1 (fun m o ↦ (m.1, keepR m.2 o)) A
    (Equiv.uniqueProd A Unit).symm ρ G K k hk Kx hK
    (fun a ha ↦ (diag_of_supp hg a ha).trans hT) ht hρ
  refine le_trans (le_of_eq ?_) hl
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hw : (wv π s (some z, w)).1 = (π (s.1, z)).1 := by
    simp only [wv, hs0, Option.getD_some, zero_add]
  rw [hw]
  rfl

/-- The bad mass of the strong `k'` projection: at most `2^-432` of the weight. -/
theorem bad_k'S (hK : Kx.card ≤ 2^77) (ht : Thin π) (s : X × Z) (hs0 : s.2 = 0)
    {ρ : SubState (A × St)} (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix)
    {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T ≤ 2^72) :
    ∑' r₁ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ missK Kx (wv π s r₁).1}ᶜ (qK m₀ s.1 ρ r₁).matrix ≤
      ((2 : ℝ≥0∞)^432)⁻¹ * wt ρ :=
  bad_k'S_at m₀ π Kx p mat y f (2^72) (2^77) 432
    (Room.fits (j := 80) (by norm_num) (by norm_num)) hK ht s hs0 hρ hg hT

/-- **The bad mass of the strong `h` projection at any ceiling**: after one `k'` read, grade at
most `G` and at most `K` missed capacities cost `2^-k` when `(G + 2^76 + K) 2^k ≤ 2^512`. -/
theorem bad_hS_at (G K k : ℕ) (hk : (G + 2^76 + K) * 2^k ≤ 2^512) (hK : Kh.card ≤ K)
    (s : X × Z) (r₁ : Option Z × (Finset S × M))
    {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} σ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) σ.matrix) (hT : T ≤ G) :
    ∑' r₂ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ missH Kh (cv π s r₁ r₂)}ᶜ (qK' m₀ (wv π s r₁).1 σ r₂).matrix ≤
      ((2 : ℝ≥0∞)^k)⁻¹ * wt σ := by
  let _ := p.params
  have h0 (w : Finset S × M) : diagMass {a | a.2 ∈ missH Kh (cv π s r₁ (none, w))}ᶜ
      (qK' m₀ (wv π s r₁).1 σ (none, w)).matrix = 0 := by
    rw [show (qK' m₀ (wv π s r₁).1 σ (none, w)).matrix = 0 from none_readK' m₀ w hσ, diagMass_zero]
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  have hl := live_cap_miss_at p mat π y f m₀ (wv π s r₁).1 (fun m o ↦ (m.1, keepR m.2 o)) A
    (Equiv.uniqueProd A Unit).symm σ G K k hk Kh hK (wv π s r₁).2
    (fun a ha ↦ (diag_of_supp hg a ha).trans hT) hσ
  refine le_trans (le_of_eq ?_) hl
  rfl

/-- The bad mass of the strong `h` projection after one `k'` read: at most `2^-434`. -/
theorem bad_hS (hK : Kh.card ≤ 2^77) (s : X × Z) (r₁ : Option Z × (Finset S × M))
    {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} σ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) σ.matrix) (hT : T ≤ 2^72) :
    ∑' r₂ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ missH Kh (cv π s r₁ r₂)}ᶜ (qK' m₀ (wv π s r₁).1 σ r₂).matrix ≤
      ((2 : ℝ≥0∞)^434)⁻¹ * wt σ :=
  bad_hS_at m₀ π Kh p mat y f (2^72) (2^77) 434
    (Room.fits (j := 78) (by norm_num) (by norm_num)) hK s r₁ hσ hg hT

/-- **The strong projections of one digest call cost at most `2^-216 + 2^-217` in amplitude**
(`≤ 2^-190`, `strong_amplitude_le`), for every payoff continuation, on a state whose input `k`
cell is fresh and whose actual grade is below `2^72 - 1`, with at most `2^77` missed sites each. -/
theorem trialS_cut (hKx : Kx.card ≤ 2^77) (hKh : Kh.card ≤ 2^77) (ht : Thin π) (s : X × Z)
    (hs0 : s.2 = 0) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) {ρ : SubState (A × St)}
    (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T + 1 ≤ 2^72) :
    trialS m₀ π Kx Kh false s u F ρ ^ (2⁻¹ : ℝ) ≤ trialS m₀ π Kx Kh true s u F ρ ^ (2⁻¹ : ℝ) +
      (((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^434)⁻¹ ^ (2⁻¹ : ℝ)) * wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  have htrial := trialS_eq (A := A) m₀ π Kx Kh
  have hsupp (r₁) := supp_t₁S m₀ π Kx s ρ r₁
  have hgr (r₁ : Option Z × (Finset S × M)) := grade_keep π p mat y f
    (guard true (missK Kx (wv π s r₁).1))
    (grade_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ hg)
  have c₁ : trialS m₀ π Kx Kh false s u F ρ ^ (2⁻¹ : ℝ) ≤
      (∑' r₁, afterKS m₀ π Kh false s u F r₁ (t₁S m₀ π Kx true s ρ r₁)) ^ (2⁻¹ : ℝ) +
        (((2 : ℝ≥0∞)^432)⁻¹ * wt ρ) ^ (2⁻¹ : ℝ) := by
    rw [htrial]
    refine (rpow_inv_two_tsum_le_of_le_add fun r₁ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono
        (bad_k'S m₀ π Kx p mat y f hKx ht s hs0 hρ hg ((Nat.le_succ T).trans hT))))
    have hd := (payoff_afterKS m₀ π Kh false s u hF r₁).drop
      {a | a.2 ∈ missK Kx (wv π s r₁).1} (qK m₀ s.1 ρ r₁)
    have e : t₁S m₀ π Kx false s ρ r₁ = join (qK m₀ s.1 ρ r₁) := by
      simp only [t₁S, guard, Bool.false_eq_true, ↓reduceIte, keep_univ]
    rw [e]
    exact hd
  have c₂ (r₁ : Option Z × (Finset S × M)) :
      afterKS m₀ π Kh false s u F r₁ (t₁S m₀ π Kx true s ρ r₁) ^ (2⁻¹ : ℝ) ≤
        afterKS m₀ π Kh true s u F r₁ (t₁S m₀ π Kx true s ρ r₁) ^ (2⁻¹ : ℝ) +
          (((2 : ℝ≥0∞)^434)⁻¹ * wt (t₁S m₀ π Kx true s ρ r₁)) ^ (2⁻¹ : ℝ) := by
    refine (rpow_inv_two_tsum_le_of_le_add fun r₂ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono
        (bad_hS m₀ π Kh p mat y f hKh s r₁ (hsupp r₁) (hgr r₁) hT)))
    have hd := (payoff_afterK' m₀ π s u hF r₁ r₂).drop {a | a.2 ∈ missH Kh (cv π s r₁ r₂)}
      (qK' m₀ (wv π s r₁).1 (t₁S m₀ π Kx true s ρ r₁) r₂)
    simp only [guard, Bool.false_eq_true, ↓reduceIte]
    rw [show {a : (Unit × A) × St | a.2 ∈ (Set.univ : Set St)} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ Set.mem_univ _, retain_univ]
    exact hd
  have hsum : ∑' r₁, ((2 : ℝ≥0∞)^434)⁻¹ * wt (t₁S m₀ π Kx true s ρ r₁) ≤
      ((2 : ℝ≥0∞)^434)⁻¹ * wt ρ := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_wt_t₁S m₀ π Kx true s ρ) _
  have c₃ := (rpow_inv_two_tsum_le_of_le_add c₂).trans
    (add_le_add le_rfl (Compare.root_mono hsum))
  rw [← htrial] at c₃
  refine c₁.trans ((add_le_add c₃ le_rfl).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), add_mul]
  ring

end cut

/-! ### The ideal law of the strong call -/

/-- **The strong projected call has the ideal digest law.** -/
theorem trialS_law {Bad : Set St} (hB : ReadStable (S := S) (M := M) Bad) (s : X × Z)
    (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} {f : HashOutput → ℝ≥0∞}
    {ρ : SubState (A × St)}
    (hF : ∀ r₁ r₂ r₃, F (tout π s r₁ r₂ r₃) (t₃S m₀ π Kx Kh true s u ρ r₁ r₂ r₃) ≤
      f (tout π s r₁ r₂ r₃) * diagMass {a | a.2 ∈ Bad} (t₃S m₀ π Kx Kh true s u ρ r₁ r₂ r₃).matrix)
    (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix) :
    trialS m₀ π Kx Kh true s u F ρ ≤ avg f * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  unfold trialS
  have hH (r₁ r₂ : Option Z × (Finset S × M)) :
      ∑' r₃, F (tout π s r₁ r₂ r₃) (t₃S m₀ π Kx Kh true s u ρ r₁ r₂ r₃) ≤
        avg f * diagMass {a | a.2 ∈ Bad} (t₂S m₀ π Kx Kh true s ρ r₁ r₂).matrix := by
    refine (tsum_le_tsum fun r₃ ↦ hF r₁ r₂ r₃).trans (le_of_eq ?_)
    simp only [t₃S, diag_join_snd]
    exact tsum_diag_qH m₀ hB _ _ _ (fun y ↦ f y) (supp_t₂S m₀ π Kx Kh s ρ r₁ r₂)
  have hK' (r₁ : Option Z × (Finset S × M)) :
      ∑' r₂, diagMass {a | a.2 ∈ Bad} (t₂S m₀ π Kx Kh true s ρ r₁ r₂).matrix ≤
        diagMass {a | a.2 ∈ Bad} (t₁S m₀ π Kx true s ρ r₁).matrix :=
    (tsum_le_tsum fun r₂ ↦ diag_keep _ _).trans
      (tsum_diag_qK' m₀ hB _ (supp_t₁S m₀ π Kx s ρ r₁)).le
  have hK : ∑' r₁, diagMass {a | a.2 ∈ Bad} (t₁S m₀ π Kx true s ρ r₁).matrix ≤
      diagMass {a | a.2 ∈ Bad} ρ.matrix :=
    (tsum_le_tsum fun r₁ ↦ diag_keep _ _).trans (tsum_diag_qK m₀ hB _ hρ).le
  calc _ ≤ ∑' r₁, ∑' r₂, avg f * diagMass {a | a.2 ∈ Bad} (t₂S m₀ π Kx Kh true s ρ r₁ r₂).matrix :=
        tsum_le_tsum fun r₁ ↦ tsum_le_tsum fun r₂ ↦ hH r₁ r₂
    _ ≤ ∑' r₁, avg f * diagMass {a | a.2 ∈ Bad} (t₁S m₀ π Kx true s ρ r₁).matrix := by
        refine tsum_le_tsum fun r₁ ↦ ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hK' r₁) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hK _

/-! ### Supports of the reached states -/

theorem grade_t₃S (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
    (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} {t : ℕ}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) ρ.matrix) (r₁ r₂ r₃) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 3)) (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃).matrix := by
  let _ := p.params
  have h₁ := grade_keep π p mat y f (guard pr (missK Kx (wv π s r₁).1))
    (grade_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ h)
  have h₂ := grade_keep π p mat y f (guard pr (missH Kh (cv π s r₁ r₂)))
    (grade_qpost m₀ π p mat y f (liftRead (.readK' (wv π s r₁).1 keepR)) r₂ h₁)
  exact grade_join π p mat y f (grade_qpost m₀ π p mat y f
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃ h₂)

theorem freshAll_t₃S (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {L : List X}
    (hL : s.1 ∉ L) {ρ : SubState (A × St)}
    (h : QuerySupportedOn Prod.snd (FreshAll L) ρ.matrix) (r₁ r₂ r₃) :
    QuerySupportedOn Prod.snd (FreshAll (S := S) (M := M) L)
      (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃).matrix := by
  have h₁ := supp_keep (guard pr (missK Kx (wv π s r₁).1))
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK s.1 keepR)) r₁
      (fun t t' hk ht x hx ↦ fresh_readK (x := s.1) (fun e ↦ hL (e ▸ hx)) hk
        ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h)
  have h₂ := supp_keep (guard pr (missH Kh (cv π s r₁ r₂)))
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
      (fun t t' hk ht x hx ↦ fresh_readK' hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₁)
  exact supp_join (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L)
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃
    (fun t t' hk ht x hx ↦ fresh_readH hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₂)

/-! ## The strong scan -/

section scan

variable (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

/-- **The stopped scan with the strong projections** (`pr = true`; `pr = false` is the actual
scan, `scanVS_false`). -/
noncomputable def scanVS (pr : Bool) :
    List Base → (List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) → SubState (A × St) → ℝ≥0∞
  | [], G, ρ => G [] ρ
  | b :: bs, G, ρ => trialS m₀ π Kx Kh pr (inState (inp b)) (u (inp b))
      (fun y σ ↦ if hit y then G [(b, y)] σ else scanVS pr bs (fun tr ↦ G ((b, y) :: tr)) σ) ρ

theorem scanVS_false (bs : List Base) (G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞)
    (ρ : SubState (A × St)) :
    scanVS m₀ π Kx Kh inp u hit false bs G ρ = scanV m₀ π inp u hit false bs G ρ := by
  induction bs generalizing G ρ with
  | nil => rfl
  | cons b bs ih =>
    simp only [scanVS, scanV, trialS_false]
    congr 1
    funext y σ
    split_ifs
    · rfl
    · exact ih _ σ

theorem payoff_scanVS (pr : Bool) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr)) :
    Payoff (scanVS m₀ π Kx Kh inp u hit pr bs G) := by
  induction bs generalizing G with
  | nil => exact hG []
  | cons b bs ih =>
    show Payoff (fun ρ ↦ scanVS m₀ π Kx Kh inp u hit pr (b :: bs) G ρ)
    simp only [scanVS]
    refine payoff_trialS m₀ π Kx Kh pr _ _ fun y ↦ ?_
    by_cases h : hit y
    · simp only [h, ↓reduceIte]
      exact hG _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih fun tr ↦ hG _

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- **The strong projections of the whole scan cost at most `|bs| (2^-216 + 2^-217)` in
amplitude** against the actual scan, for every payoff continuation. -/
theorem scanS_cut (hKx : Kx.card ≤ 2^77) (hKh : Kh.card ≤ 2^77) (ht : Thin π) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr))
    {ρ : SubState (A × St)} (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T + 3 * bs.length ≤ 2^72) :
    scanVS m₀ π Kx Kh inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      scanVS m₀ π Kx Kh inp u hit true bs G ρ ^ (2⁻¹ : ℝ) +
        bs.length * (((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^434)⁻¹ ^ (2⁻¹ : ℝ)) *
          wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  induction bs generalizing G ρ T with
  | nil =>
    show G [] ρ ^ (2⁻¹ : ℝ) ≤ G [] ρ ^ (2⁻¹ : ℝ) + _
    rw [List.length_nil, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  | cons b bs ih =>
    set a := ((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^434)⁻¹ ^ (2⁻¹ : ℝ)
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : (inState (inp b)).1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false (inState (inp b)).1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    have hlen : T + 3 + 3 * bs.length ≤ 2^72 := by
      simp only [List.length_cons] at hT
      linarith
    have hF (pr : Bool) : ∀ y, Payoff (fun σ ↦ if hit y then G [(b, y)] σ else
        scanVS m₀ π Kx Kh inp u hit pr bs (fun tr ↦ G ((b, y) :: tr)) σ) := fun y ↦ by
      by_cases h : hit y
      · simp only [h, ↓reduceIte]
        exact hG _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact payoff_scanVS m₀ π Kx Kh inp u hit pr bs fun tr ↦ hG _
    have c₁ := trialS_cut m₀ π Kx Kh p mat y f hKx hKh ht (inState (inp b)) (inState_snd _)
      (u (inp b)) (hF false) hρb hg (by linarith)
    have c₂ := trialS_shift m₀ π Kx Kh true (inState (inp b)) (u (inp b)) (F := fun y σ ↦
        if hit y then G [(b, y)] σ else
          scanVS m₀ π Kx Kh inp u hit false bs (fun tr ↦ G ((b, y) :: tr)) σ)
      (G := fun y σ ↦
        if hit y then G [(b, y)] σ else
          scanVS m₀ π Kx Kh inp u hit true bs (fun tr ↦ G ((b, y) :: tr)) σ)
      (bs.length * a) (ρ := ρ) fun r₁ r₂ r₃ ↦ by
        by_cases h : hit (tout π (inState (inp b)) r₁ r₂ r₃)
        · simp only [h, ↓reduceIte]
          exact le_self_add
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact ih (G := fun tr ↦ G ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
            (fun tr ↦ hG _) hnd'
            (freshAll_t₃S m₀ π Kx Kh true _ _ hb hρs r₁ r₂ r₃)
            (grade_t₃S m₀ π Kx Kh p mat y f true _ _ hg r₁ r₂ r₃) hlen
    change scanVS m₀ π Kx Kh inp u hit false (b :: bs) G ρ ^ (2⁻¹ : ℝ) ≤
      scanVS m₀ π Kx Kh inp u hit true (b :: bs) G ρ ^ (2⁻¹ : ℝ) + _
    simp only [scanVS]
    refine c₁.trans ((add_le_add c₂ le_rfl).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [a]
    ring

/-- **The strong projected scan has the ideal stopped law.** -/
theorem scanS_law {Bad : Set St} (hB : ReadStable (S := S) (M := M) Bad) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    {g : List (Base × HashOutput) → ℝ≥0∞}
    (hG : ∀ tr σ, G tr σ ≤ g tr * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix) :
    scanVS m₀ π Kx Kh inp u hit true bs G ρ ≤ ideal hit bs g * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  induction bs generalizing G g ρ with
  | nil => exact hG [] ρ
  | cons b bs ih =>
    have hnd' : (cells inp bs).Nodup := (List.nodup_cons.mp hnd).2
    have hb : (inState (inp b)).1 ∉ cells inp bs := (List.nodup_cons.mp hnd).1
    have hρb : QuerySupportedOn Prod.snd {t | Fresh false (inState (inp b)).1 t} ρ.matrix :=
      hρ.imp fun t ht ↦ ht _ List.mem_cons_self
    have hρs : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix :=
      hρ.imp fun t ht x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    refine trialS_law m₀ π Kx Kh hB (inState (inp b)) (u (inp b))
      (f := fun y ↦ if hit y then g [(b, y)] else ideal hit bs fun tr ↦ g ((b, y) :: tr))
      (fun r₁ r₂ r₃ ↦ ?_) hρb
    by_cases h : hit (tout π (inState (inp b)) r₁ r₂ r₃)
    · simp only [h, ↓reduceIte]
      exact hG _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih (G := fun tr ↦ G ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
        (g := fun tr ↦ g ((b, tout π (inState (inp b)) r₁ r₂ r₃) :: tr))
        (fun tr σ ↦ hG _ σ) hnd' (freshAll_t₃S m₀ π Kx Kh true _ _ hb hρs r₁ r₂ r₃)

end scan

/-! ## The static sector through the strong steps -/

section sector

variable {Bg : Triple.Registry X Z} {F : DbReg X Z → Prop} (hF : Triple.On Bg F)
  (E : Set (Live.State X Z S M)) [DecidablePred (· ∈ E)]
  (hE : ∀ s : Live.State X Z S M, s ∈ E ↔ F s.1)

include hF hE

/-- **A read commutes with every decompressed event on a registry.** -/
theorem qpost_ecut (c : HwRead X Z (Finset S × M)) (σ : SubState (A × St)) (r : c.Result) :
    qpost m₀ c (Sector.ecut E σ) r = Sector.ecut E (qpost m₀ c σ r) :=
  Triple.runtimeR_post_ecut3 m₀ E hF hE (i := rport c) trivial A (rsplit c A) r σ

omit hF hE in
/-- The relabelling back commutes with every decompressed event. -/
theorem join_ecut (τ : SubState ((Unit × A) × St)) :
    join (Sector.ecut E τ) = Sector.ecut E (join τ) :=
  SubState.ext (Sector.frame_branch_conj LocalSig.Interp.instruments (joinOp A)
    (D := QReg.of St) (hwDecProj E) () τ.matrix)

omit hE in
/-- A cut invariant off the registry commutes with the decompressed event. -/
theorem keep_ecut {G : Set St} (hG : ∀ s s' : St, Triple.Agree Bg s s' → (s ∈ G ↔ s' ∈ G))
    (τ : SubState ((Unit × A) × St)) (hE : ∀ s, s ∈ E ↔ F s.1) :
    keep G (Sector.ecut E τ) = Sector.ecut E (keep G τ) := by
  unfold keep
  rw [Triple.retain_ecut3 E hF hE (G := {a : (Unit × A) × St | a.2 ∈ G})
    (fun a b hab ↦ hG a.2 b.2 hab.2) τ, join_ecut]

omit hF hE in
theorem guard_missK_inv (hB : Bg.2.2 ⊆ Kx) (pr : Bool) (x : X) :
    ∀ s s' : St, Triple.Agree Bg s s' → (s ∈ guard pr (missK Kx x) ↔ s' ∈ guard pr (missK Kx x)) := by
  intro s s' h
  cases pr
  · exact Iff.rfl
  · show (Fresh true x s ∧ x ∉ Kx) ↔ (Fresh true x s' ∧ x ∉ Kx)
    by_cases hx : x ∈ Kx
    · simp [hx]
    · have h1 : s.1.2.2 x = s'.1.2.2 x := h.2.2.1 x fun hb ↦ hx (hB hb)
      have h2 : s.2.1.2.2 x = s'.2.1.2.2 x := by rw [h.2.2.2]
      simp only [Fresh, ite_true, h1, h2]

omit hF hE in
theorem guard_missH_inv (hB : Bg.1 ⊆ Kh) (pr : Bool) (c : Z) :
    ∀ s s' : St, Triple.Agree Bg s s' → (s ∈ guard pr (missH Kh c) ↔ s' ∈ guard pr (missH Kh c)) := by
  intro s s' h
  cases pr
  · exact Iff.rfl
  · show (Stopped.FreshH c s ∧ c ∉ Kh) ↔ (Stopped.FreshH c s' ∧ c ∉ Kh)
    by_cases hc : c ∈ Kh
    · simp [hc]
    · have h1 : s.1.1 c = s'.1.1 c := h.1 c fun hb ↦ hc (hB hb)
      have h2 : s.2.1.1 c = s'.2.1.1 c := by rw [h.2.2.2]
      simp only [Stopped.FreshH, h1, h2]

variable (hBx : Bg.2.2 ⊆ Kx) (hBh : Bg.1 ⊆ Kh)

include hBx in
theorem t₁S_ecut (pr : Bool) (s : X × Z) (ρ : SubState (A × St)) (r₁ : Option Z × (Finset S × M)) :
    t₁S m₀ π Kx pr s (Sector.ecut E ρ) r₁ = Sector.ecut E (t₁S m₀ π Kx pr s ρ r₁) := by
  unfold t₁S qK
  erw [qpost_ecut m₀ hF E hE]
  exact keep_ecut hF E (guard_missK_inv Kx hBx pr _) _ hE

include hBx hBh in
theorem t₂S_ecut (pr : Bool) (s : X × Z) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) :
    t₂S m₀ π Kx Kh pr s (Sector.ecut E ρ) r₁ r₂ = Sector.ecut E (t₂S m₀ π Kx Kh pr s ρ r₁ r₂) := by
  unfold t₂S qK'
  rw [t₁S_ecut m₀ π Kx hF E hE hBx]
  erw [qpost_ecut m₀ hF E hE]
  exact keep_ecut hF E (guard_missH_inv Kh hBh pr _) _ hE

include hBx hBh in
/-- **Every strong step commutes with the decompressed event on the static registry.** -/
theorem t₃S_ecut (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ r₃) :
    t₃S m₀ π Kx Kh pr s u (Sector.ecut E ρ) r₁ r₂ r₃ =
      Sector.ecut E (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) := by
  unfold t₃S
  rw [t₂S_ecut m₀ π Kx Kh hF E hE hBx hBh]
  unfold qH
  erw [qpost_ecut m₀ hF E hE]
  exact join_ecut E _

include hBx hBh in
/-- **The strong call sees only sector states**: it commutes with the decompressed event. -/
theorem trialS_ecut (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (G : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialS m₀ π Kx Kh pr s u G (Sector.ecut E ρ) =
      trialS m₀ π Kx Kh pr s u (fun y σ ↦ G y (Sector.ecut E σ)) ρ := by
  unfold trialS
  simp only [t₃S_ecut m₀ π Kx Kh hF E hE hBx hBh]

include hBx hBh in
/-- **The strong scan sees only sector states.** -/
theorem scanVS_ecut (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M)
    (hit : HashOutput → Bool) (pr : Bool) (bs : List Base)
    (G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    scanVS m₀ π Kx Kh inp u hit pr bs G (Sector.ecut E ρ) =
      scanVS m₀ π Kx Kh inp u hit pr bs (fun tr σ ↦ G tr (Sector.ecut E σ)) ρ := by
  induction bs generalizing G ρ with
  | nil => rfl
  | cons b bs ih =>
    simp only [scanVS]
    rw [trialS_ecut m₀ π Kx Kh hF E hE hBx hBh]
    congr 1
    funext y σ
    split_ifs
    · rfl
    · exact ih _ σ

omit hF hE in
theorem ecut_ecut {B' : Type} [Fintype B'] [DecidableEq B'] (σ : SubState (B' × St)) :
    Sector.ecut E (Sector.ecut E σ) = Sector.ecut E σ := by
  refine SubState.ext ?_
  rw [Sector.ecut_matrix, Sector.ecut_matrix, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    Sector.one_kron_hwDecProj_idem]

include hBx hBh in
/-- **A substate in the static sector stays in it through every strong step.** -/
theorem t₃S_fixed (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : Sector.ecut E ρ = ρ) (r₁ r₂ r₃) :
    Sector.ecut E (t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃) = t₃S m₀ π Kx Kh pr s u ρ r₁ r₂ r₃ := by
  rw [← hρ, ← t₃S_ecut m₀ π Kx Kh hF E hE hBx hBh, ecut_ecut, hρ]

include hBx hBh in
/-- **From a sector state, the continuation of the strong scan only sees sector states.** -/
theorem scanVS_of_fixed (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M)
    (hit : HashOutput → Bool) (pr : Bool) (bs : List Base)
    (G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞) {ρ : SubState (A × St)}
    (hρ : Sector.ecut E ρ = ρ) :
    scanVS m₀ π Kx Kh inp u hit pr bs G ρ =
      scanVS m₀ π Kx Kh inp u hit pr bs (fun tr σ ↦ G tr (Sector.ecut E σ)) ρ := by
  conv_lhs => rw [← hρ]
  exact scanVS_ecut m₀ π Kx Kh hF E hE hBx hBh inp u hit pr bs G ρ

end sector

end leanSphincs.QuantumGame.Qrpm.Trial

end
