module

public import Proof.Qrpm.Multi.Forest
public import Proof.Qrpm.Assembly.DeployTrialStart

@[expose] public section

/-!
# The global trial registry of all users (multi-user QRPM)

All users share one permutation `π` and **one** background triple `t = (h, k, k')`. The static
trials are indexed by `(i, key, counter)` for every user `i`, every active key and every counter
below the cutoff (`gTrials`, `n · #trials ≤ n · 2^50` of them). Trial `(i, q)` enters `π` at its
one-block rate `gRate`, a function of user `i`'s public parameter and graph data, reads `k` there,
leaves at the middle rate `gXi` (the `k'` cell) and the capacity `gCap` (the `h` cell).

* **The registry** `gReg π t = (gCaps, gRates, gXis)`: the union over all users of the per-user
  trial registries (`le_gReg`), still with one triple.
* **Staged congruence** (`gXis_congr`, `gCaps_congr`, `gReg_congr`, `gStatic_congr`): the middle
  rates read `k` only at the rates, the caps read `k'` only at the middle rates. Fixing `k` first,
  `k'` at the resulting rates next and `h` last, triples agreeing on the registry of `t₀` have the
  registry and the static rows of `t₀`. The sector relation is symmetric (`agreeOn_gReg_comm`).
* **Sector weight** (`avg_flag_sector`): the uniform probability that a full triple lies in the
  sector of `t₀` is the product of inverse cardinalities `regWeight (gReg π t₀)` over the occupied
  cells, with no reweighting. On injective trial cells (`regWeight_gReg_of_inj`) it is
  `|X|⁻¹^N · |Z|⁻¹^N · |Z|⁻¹^N` for `N = n · #trials`.
* **Counts** (`card_gTrials_le`, `card_gRates_le`, `card_gXis_le`, `card_gCaps_le`): every part has at
  most `n · 2^50` cells, the global count, not a per-user one; the trial rates are injective on the
  global index whenever the static entering rates of the joint forest are (`gRate_injOn`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView leanSphincs.Quantum.Selection Paths FixedTrial StaticWave.Triple
open leanSphincs.Concrete (OtsKey)
open _root_.Quantum _root_.Quantum.Sponge

/-! ## Agreement on a registry and its uniform weight -/

section agree

/-- **Agreement on a finite set has probability `|V|⁻¹ ^ #S`** for a uniform function. -/
theorem avg_flag_agree {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [Nonempty V]
    (S : Finset D) (g₀ : D → V) :
    avg (fun g : D → V ↦ flag (∀ x ∈ S, g x = g₀ x)) = (Fintype.card V : ℝ≥0∞)⁻¹ ^ #S := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : D ↦ V)
  rw [← avg_equiv e.symm, avg_prod]
  have h (a : ↥S → V) (g : {x // x ∉ S} → V) :
      flag (∀ x ∈ S, e.symm (a, g) x = g₀ x) = flag (a = fun x ↦ g₀ x.1) := by
    congr 1
    refine propext ⟨fun hx ↦ funext fun x ↦ ?_, fun ha x hx ↦ ?_⟩
    · have := hx x.1 x.2
      rwa [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left x.2] at this
    · rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hx, ha]
  simp only [h, avg_const]
  rw [avg_flag_point, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ENNReal.inv_pow]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Z] [DecidableEq Z]
  [Nonempty Z]

/-- The triple `t` agrees with `t₀` on every cell of the registry `B`. -/
def AgreeOn (B : Registry X Z) (t t₀ : SpongeKeys X Z) : Prop :=
  (∀ z ∈ B.1, t.1 z = t₀.1 z) ∧ (∀ x ∈ B.2.1, t.2.1 x = t₀.2.1 x) ∧
    ∀ x ∈ B.2.2, t.2.2 x = t₀.2.2 x

theorem AgreeOn.symm {B : Registry X Z} {t t₀ : SpongeKeys X Z} (h : AgreeOn B t t₀) :
    AgreeOn B t₀ t :=
  ⟨fun z hz ↦ (h.1 z hz).symm, fun x hx ↦ (h.2.1 x hx).symm, fun x hx ↦ (h.2.2 x hx).symm⟩

/-- **The weight of a registry sector**: the product of the inverse cardinalities of the value
sets over the occupied cells. -/
noncomputable def regWeight (B : Registry X Z) : ℝ≥0∞ :=
  (Fintype.card X : ℝ≥0∞)⁻¹ ^ #B.1 *
    ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #B.2.1 * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #B.2.2)

theorem flag_and3 (A B C : Prop) : flag (A ∧ B ∧ C) = flag A * (flag B * flag C) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha, hb, hc]

/-- **A fixed registry sector has the uniform weight** over full triples `(k, k', h)`. -/
theorem avg_flag_agreeOn (B : Registry X Z) (t₀ : SpongeKeys X Z) :
    avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
      flag (AgreeOn B (h, k, k') t₀)) = regWeight B := by
  simp only [AgreeOn, flag_and3]
  have e (k : X → Z) (k' : X → Z) :
      avg (fun h : Z → X ↦ flag (∀ z ∈ B.1, h z = t₀.1 z) *
        (flag (∀ x ∈ B.2.1, k x = t₀.2.1 x) * flag (∀ x ∈ B.2.2, k' x = t₀.2.2 x))) =
        (Fintype.card X : ℝ≥0∞)⁻¹ ^ #B.1 *
          (flag (∀ x ∈ B.2.1, k x = t₀.2.1 x) * flag (∀ x ∈ B.2.2, k' x = t₀.2.2 x)) := by
    simp only [mul_comm (flag (∀ z ∈ B.1, _ = t₀.1 z))]
    rw [avg_mul, avg_flag_agree, mul_comm]
  simp only [e, avg_mul]
  simp only [mul_comm (flag (∀ x ∈ B.2.1, _ = t₀.2.1 x))]
  simp only [avg_mul, avg_flag_agree]
  rw [mul_comm ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #B.2.2), regWeight]

end agree

/-! ## The registry of all users -/

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat) (y : Fin n → Round → X)

/-- **The trials of all users**: `(i, key, counter)`. -/
def gTrials : Finset (Fin n × (OtsKey × ℕ)) := (univ : Finset (Fin n)) ×ˢ trials

/-- The entering rate of a trial of user `i`: the `k` cell. -/
def gRate (iq : Fin n × (OtsKey × ℕ)) : X :=
  trialRate (M iq.1).P (dataJ M y iq.1) iq.2.1 iq.2.2

/-- The middle rate of a trial: the `k'` cell. -/
def gXi (π : Equiv.Perm (X × Z)) (k : X → Z) (iq : Fin n × (OtsKey × ℕ)) : X :=
  trialXi (M iq.1).P (dataJ M y iq.1) π k iq.2.1 iq.2.2

/-- The output capacity of a trial: the `h` cell. -/
def gCap (π : Equiv.Perm (X × Z)) (k k' : X → Z) (iq : Fin n × (OtsKey × ℕ)) : Z :=
  trialCap (M iq.1).P (dataJ M y iq.1) π k k' iq.2.1 iq.2.2

/-- The trial rates of all users. -/
noncomputable def gRates : Finset X := (gTrials (n := n)).image (gRate M y)

/-- The trial middle rates of all users. -/
noncomputable def gXis (π : Equiv.Perm (X × Z)) (k : X → Z) : Finset X :=
  (gTrials (n := n)).image (gXi M y π k)

/-- The trial caps of all users. -/
noncomputable def gCaps (π : Equiv.Perm (X × Z)) (k k' : X → Z) : Finset Z :=
  (gTrials (n := n)).image (gCap M y π k k')

/-- **The global trial registry** of the one triple `t = (h, k, k')`. -/
noncomputable def gReg (π : Equiv.Perm (X × Z)) (t : SpongeKeys X Z) : Registry X Z :=
  (gCaps M y π t.2.1 t.2.2, gRates M y, gXis M y π t.2.1)

/-- **The static rows of all trials**: the triple restricted to the global registry. -/
noncomputable def gStatic (π : Equiv.Perm (X × Z)) (t : SpongeKeys X Z) : Hw X Z :=
  (fun z ↦ if z ∈ gCaps M y π t.2.1 t.2.2 then some (t.1 z) else none,
    fun x ↦ if x ∈ gRates M y then some (t.2.1 x) else none,
    fun x ↦ if x ∈ gXis M y π t.2.1 then some (t.2.2 x) else none)

variable {M y}

theorem mem_gTrials {iq : Fin n × (OtsKey × ℕ)} : iq ∈ gTrials ↔ iq.2 ∈ trials := by
  simp [gTrials]

theorem gRate_mem {iq : Fin n × (OtsKey × ℕ)} (h : iq ∈ gTrials) : gRate M y iq ∈ gRates M y :=
  mem_image_of_mem _ h

theorem gXi_mem (π : Equiv.Perm (X × Z)) (k : X → Z) {iq : Fin n × (OtsKey × ℕ)}
    (h : iq ∈ gTrials) : gXi M y π k iq ∈ gXis M y π k :=
  mem_image_of_mem _ h

theorem gCap_mem (π : Equiv.Perm (X × Z)) (k k' : X → Z) {iq : Fin n × (OtsKey × ℕ)}
    (h : iq ∈ gTrials) : gCap M y π k k' iq ∈ gCaps M y π k k' :=
  mem_image_of_mem _ h

/-! ### Every user's registry is inside the global one -/

theorem trialRates_subset (i : Fin n) : SkeletonMixed.trialRates (M i) (y i) ⊆ gRates M y := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
  exact gRate_mem (iq := (i, q)) (mem_gTrials.2 hq)

theorem trialXis_subset (π : Equiv.Perm (X × Z)) (k : X → Z) (i : Fin n) :
    SkeletonMixed.trialXis (M i) (y i) π k ⊆ gXis M y π k := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
  exact gXi_mem π k (iq := (i, q)) (mem_gTrials.2 hq)

theorem trialCaps_subset (π : Equiv.Perm (X × Z)) (k k' : X → Z) (i : Fin n) :
    SkeletonMixed.trialCaps (M i) (y i) π k k' ⊆ gCaps M y π k k' := by
  intro z hz
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
  exact gCap_mem π k k' (iq := (i, q)) (mem_gTrials.2 hq)

/-- **Each user's trial registry is inside the global registry** of the same triple. -/
theorem le_gReg (π : Equiv.Perm (X × Z)) (t : SpongeKeys X Z) (i : Fin n) :
    Le (SkeletonMixed.trialCaps (M i) (y i) π t.2.1 t.2.2, SkeletonMixed.trialRates (M i) (y i),
      SkeletonMixed.trialXis (M i) (y i) π t.2.1) (gReg M y π t) :=
  ⟨trialCaps_subset π _ _ i, trialRates_subset i, trialXis_subset π _ i⟩

open Spec Private in
/-- The signer's trial registry of user `i` is inside the global registry. -/
theorem reg_le_gReg (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
    (y : Fin n → @Round p.params → X) (π : Equiv.Perm (X × Z)) (t : SpongeKeys X Z) (i : Fin n) :
    Le (DeployTrial.reg π p (A i) (T i) (y i) t) (@gReg p.params n (mats p A T) y π t) := by
  let _ := p.params
  obtain ⟨H, k, k'⟩ := t
  rw [DeployTrial.reg_eq]
  exact le_gReg (M := mats p A T) π (H, k, k') i

/-! ### Staged congruence: `k`, then `k'`, then `h` -/

/-- The middle rates read `k` only at the rates. -/
theorem gXis_congr (π : Equiv.Perm (X × Z)) {k₁ k₂ : X → Z}
    (h : ∀ x ∈ gRates M y, k₁ x = k₂ x) : gXis M y π k₁ = gXis M y π k₂ :=
  image_congr fun _ hiq ↦ trialXi_congr π (h _ (gRate_mem hiq))

/-- The caps read `k` only at the rates and `k'` only at the middle rates. -/
theorem gCaps_congr (π : Equiv.Perm (X × Z)) {k₁ k₂ k₁' k₂' : X → Z}
    (h : ∀ x ∈ gRates M y, k₁ x = k₂ x) (h' : ∀ x ∈ gXis M y π k₂, k₁' x = k₂' x) :
    gCaps M y π k₁ k₁' = gCaps M y π k₂ k₂' :=
  image_congr fun _ hiq ↦ trialCap_congr π (h _ (gRate_mem hiq)) (h' _ (gXi_mem π k₂ hiq))

/-- **Congruence of the registry**: a triple agreeing with `t₀` on the registry of `t₀` has the
registry of `t₀`. -/
theorem gReg_congr (π : Equiv.Perm (X × Z)) {t t₀ : SpongeKeys X Z}
    (h : AgreeOn (gReg M y π t₀) t t₀) : gReg M y π t = gReg M y π t₀ := by
  obtain ⟨-, hk, hk'⟩ := h
  have e1 : gXis M y π t.2.1 = gXis M y π t₀.2.1 := gXis_congr π hk
  unfold gReg
  rw [e1, gCaps_congr π hk hk']

/-- **Congruence of the static rows.** -/
theorem gStatic_congr (π : Equiv.Perm (X × Z)) {t t₀ : SpongeKeys X Z}
    (h : AgreeOn (gReg M y π t₀) t t₀) : gStatic M y π t = gStatic M y π t₀ := by
  have hr := gReg_congr π h
  have e1 : gXis M y π t.2.1 = gXis M y π t₀.2.1 := congrArg (fun B ↦ B.2.2) hr
  have e2 : gCaps M y π t.2.1 t.2.2 = gCaps M y π t₀.2.1 t₀.2.2 := congrArg (fun B ↦ B.1) hr
  obtain ⟨hh, hk, hk'⟩ := h
  unfold gStatic
  refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
  · simp only [e2]
    split_ifs with hz
    · rw [hh z hz]
    · rfl
  · simp only
    split_ifs with hx
    · rw [hk x hx]
    · rfl
  · simp only [e1]
    split_ifs with hx
    · rw [hk' x hx]
    · rfl

/-- **The sector relation is symmetric**: `t` agrees with `t₀` on the registry of `t` iff on the
registry of `t₀`. -/
theorem agreeOn_gReg_comm (π : Equiv.Perm (X × Z)) {t t₀ : SpongeKeys X Z} :
    AgreeOn (gReg M y π t) t t₀ ↔ AgreeOn (gReg M y π t₀) t t₀ := by
  have key {t t₀ : SpongeKeys X Z} (h : AgreeOn (gReg M y π t) t t₀) :
      AgreeOn (gReg M y π t₀) t t₀ := by
    have e := gReg_congr π (t := t₀) (t₀ := t) h.symm
    rw [e]
    exact h
  exact ⟨key, fun h ↦ (key (t := t₀) (t₀ := t) h.symm).symm⟩

/-- **The sector weight**: a uniform full triple lies in the registry sector of `t₀` with
probability the product of inverse cardinalities over the occupied cells of `gReg π t₀`. -/
theorem avg_flag_sector (π : Equiv.Perm (X × Z)) (t₀ : SpongeKeys X Z) :
    avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
      flag (AgreeOn (gReg M y π (h, k, k')) (h, k, k') t₀)) = regWeight (gReg M y π t₀) := by
  simp only [agreeOn_gReg_comm π]
  exact avg_flag_agreeOn _ t₀

/-! ### Counts -/

theorem card_gTrials : #(gTrials (n := n)) = n * #trials := by
  rw [gTrials, card_product, card_univ, Fintype.card_fin]

/-- **At most `n · 2^50` trials of all users.** -/
theorem card_gTrials_le (hkeys : keyBound ≤ 2 ^ 31) : #(gTrials (n := n)) ≤ n * 2 ^ 50 := by
  rw [card_gTrials]
  exact Nat.mul_le_mul le_rfl (FixedTrial.card_trials_le hkeys)

theorem card_gRates_le : #(gRates M y) ≤ #(gTrials (n := n)) := card_image_le

theorem card_gXis_le (π : Equiv.Perm (X × Z)) (k : X → Z) :
    #(gXis M y π k) ≤ #(gTrials (n := n)) := card_image_le

theorem card_gCaps_le (π : Equiv.Perm (X × Z)) (k k' : X → Z) :
    #(gCaps M y π k k') ≤ #(gTrials (n := n)) := card_image_le

/-- **The trial rates of all users are injective** when the static entering rates of the joint
forest are. -/
theorem gRate_injOn (h : Function.Injective (xF M y)) :
    Set.InjOn (gRate M y) ↑(gTrials (n := n)) := by
  rintro ⟨i, q⟩ hq ⟨j, q'⟩ hq' e
  have hq1 : q ∈ trials := mem_gTrials.1 hq
  have hq2 : q' ∈ trials := mem_gTrials.1 hq'
  have := h (a₁ := (i, .inr ⟨q, hq1⟩)) (a₂ := (j, .inr ⟨q', hq2⟩)) e
  simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at this
  rw [this.1, this.2]

/-- **On injective trial cells the sector weight is `|X|⁻¹^N · |Z|⁻¹^N · |Z|⁻¹^N`**, `N` the number
of trials of all users. -/
theorem regWeight_gReg_of_inj (π : Equiv.Perm (X × Z)) (t : SpongeKeys X Z)
    (hr : Set.InjOn (gRate M y) ↑(gTrials (n := n)))
    (hx : Set.InjOn (gXi M y π t.2.1) ↑(gTrials (n := n)))
    (hc : Set.InjOn (gCap M y π t.2.1 t.2.2) ↑(gTrials (n := n))) :
    regWeight (gReg M y π t) =
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n)) *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n)) *
          (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n))) := by
  simp only [regWeight, gReg, gRates, gXis, gCaps, card_image_of_injOn hr, card_image_of_injOn hx,
    card_image_of_injOn hc]

end scheme

end leanSphincs.QuantumGame.Multi.Qrpm
