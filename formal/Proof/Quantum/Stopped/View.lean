module

public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Fibers.Rate
public import Proof.CoverPotential.Price

@[expose] public section

/-! The local stopped search: a trial output `y` is accepted when its index lands in the kept subtree
(`landedHit y = decide (Landed (blockIndex y))`), and the accepted output discloses its kept view
`Fibers.outputKept y : ForsPrice.View`.

Every kept view has `2^(256 - (h + k a))` landed outputs (`fibers_landedHit`), and a uniform output
is rejected with probability `1 - ForsPrice.landing = 1 - 2^-(h - r)` (`miss_landedHit`): `1023/1024`
for the standard key and `0` for the automated key. Instantiating `avg_kept`, a stopped search on
fresh outputs keeps nothing with probability `miss ^ n` and otherwise a uniform kept view.

The same holds for any uniform space projecting onto outputs with equal fibers (`Balanced`), in
particular for 1088-bit Keccak rates (`avg_kept_rate`): balanced projections preserve the miss rate
and scale the accepted fibers. -/

open Finset ENNReal

namespace leanSphincs.QuantumGame.Stopped

open leanSphincs.Security

/-! ### Balanced projections -/

section Balanced

variable {X Y V : Type}

/-- Every point of `Y` has exactly `c` preimages under `g`. -/
def Balanced (g : X → Y) (c : ℕ) : Prop :=
  ∀ y, Nat.card {x // g x = y} = c

theorem balanced_id : Balanced (id : Y → Y) 1 := fun y => by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨y, rfl⟩⟩⟩

theorem card_eq_of_balanced [Fintype X] [Fintype Y] [DecidableEq Y] {g : X → Y} {c : ℕ} (hg : Balanced g c) :
    Fintype.card X = c * Fintype.card Y := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv g), Fintype.card_sigma,
    Finset.sum_congr rfl fun y _ => Nat.card_eq_fintype_card.symm.trans (hg y), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- **A balanced projection of a uniform point is uniform.** -/
theorem avg_comp_of_balanced [Fintype X] [Fintype Y] [DecidableEq Y] {g : X → Y} {c : ℕ} (hc : c ≠ 0) (hg : Balanced g c)
    (f : Y → ℝ≥0∞) : avg (fun x => f (g x)) = avg f := by
  have hsum : ∑ x, f (g x) = c * ∑ y, f y := by
    rw [← Fintype.sum_fiberwise' g f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hg y, nsmul_eq_mul]
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  unfold avg
  rw [hsum, card_eq_of_balanced hg, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hc') (Or.inl (natCast_ne_top c)), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc' (natCast_ne_top c), one_mul]

theorem fibers_iff_card [Fintype Y] [DecidableEq V] (hit : Y → Bool) (view : Y → V) (c : ℕ) :
    Fibers hit view c ↔ ∀ v, #(univ.filter fun y => hit y = true ∧ view y = v) = c := by
  refine forall_congr' fun v => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Accepted fibers through a balanced projection: `c` points per output, `d` outputs per view. -/
theorem Fibers.comp [Fintype X] [Fintype Y] [DecidableEq Y] {hit : Y → Bool} {view : Y → V} {d : ℕ}
    (hf : Fibers hit view d) {g : X → Y} {c : ℕ} (hg : Balanced g c) :
    Fibers (hit ∘ g) (view ∘ g) (c * d) := by
  classical
  rw [fibers_iff_card] at hf ⊢
  intro v
  rw [Finset.card_filter, ← hf v, Finset.card_filter, Finset.mul_sum]
  refine (Fintype.sum_fiberwise' g fun y => if hit y = true ∧ view y = v then 1 else 0).symm.trans
    (Finset.sum_congr rfl fun y _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hg y, smul_eq_mul]

/-- A balanced projection keeps the rejection probability. -/
theorem miss_comp [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y] {hit : Y → Bool} {g : X → Y} {c : ℕ} (hc : c ≠ 0)
    (hg : Balanced g c) : miss (hit ∘ g) = miss hit :=
  avg_comp_of_balanced hc hg fun y => if hit y then 0 else 1

end Balanced

/-! ### The landed hit and the kept view -/

section Landed

variable [Params]

open Concrete Lifetime Quantum.Fibers

/-- A trial output is accepted when its index lands in the kept subtree. -/
def landedHit (y : HashOutput) : Bool := decide (Landed (blockIndex y))

theorem landedHit_eq_true (y : HashOutput) : landedHit y = true ↔ Landed (outputView y).1 :=
  decide_eq_true_iff

/-- **Every kept view has `2^(256 - (h + k a))` accepted outputs.** -/
theorem fibers_landedHit : Fibers landedHit outputKept (2 ^ (hashOutputBits - viewBits)) := by
  rw [fibers_iff_card]
  intro w
  rw [← card_landed_outputKept_fiber w]
  exact congrArg card (filter_congr fun y _ => and_congr (landedHit_eq_true y) Iff.rfl)

theorem card_landedHit : #(univ.filter fun y : HashOutput => landedHit y = true) =
    2 ^ (hashOutputBits - viewBits) * Fintype.card KeptDigestView := by
  have h := card_landed_outputKept (fun _ => True)
  simp only [and_true] at h
  rw [filter_true_of_mem fun _ _ => trivial, card_univ] at h
  rw [← h]
  exact congrArg card (filter_congr fun y _ => landedHit_eq_true y)

theorem card_hashOutput_landed : Fintype.card HashOutput =
    2 ^ (totalHeight - subtreeHeight) *
      (2 ^ (hashOutputBits - viewBits) * Fintype.card KeptDigestView) := by
  rw [card_hashOutput_eq, fullDigestView_card_factor, card_outputRest]
  ring

theorem inv_cast_mul_mul_cast (M H : ℕ) (hH : H ≠ 0) :
    ((M * H : ℕ) : ℝ≥0∞)⁻¹ * (H : ℝ≥0∞) = (M : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _)),
    mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hH) (natCast_ne_top _), mul_one]

/-- A uniform output is accepted with probability `ForsPrice.landing = 2^-(h - r)`. -/
theorem avg_landedHit :
    avg (fun y : HashOutput => if landedHit y then (1 : ℝ≥0∞) else 0) = ForsPrice.landing := by
  unfold avg ForsPrice.landing
  rw [Finset.sum_boole, card_landedHit, card_hashOutput_landed]
  exact inv_cast_mul_mul_cast _ _ (Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos).ne'

/-- **A uniform output is rejected with probability `1 - 2^-(h - r)`.** -/
theorem miss_landedHit : miss landedHit = 1 - ForsPrice.landing := by
  rw [← avg_landedHit, ← one_sub_miss, ENNReal.sub_sub_cancel one_ne_top (miss_le_one _)]

/-- **Stopped kept-view law on fresh outputs.** -/
theorem avg_kept_landed {D : Type} [Fintype D] [DecidableEq D] {ds : List D} (hds : ds.Nodup)
    (g : Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → HashOutput => g (kept landedHit outputKept (grindR landedHit f ds))) =
      (1 - ForsPrice.landing) ^ ds.length * g none +
        (1 - (1 - ForsPrice.landing) ^ ds.length) * avg fun v => g (some v) := by
  rw [avg_kept fibers_landedHit hds g, miss_landedHit]

/-- The same jointly with the exact stopping time. -/
theorem avg_kept_stop_landed {D : Type} [Fintype D] [DecidableEq D] {ds : List D}
    (hds : ds.Nodup) (g : ℕ → Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → HashOutput => g (grindR landedHit f ds).length
        (kept landedHit outputKept (grindR landedHit f ds))) =
      ∑ k ∈ Finset.range ds.length, (1 - ForsPrice.landing) ^ k * (1 - (1 - ForsPrice.landing)) *
          avg (fun v => g (k + 1) (some v)) +
        (1 - ForsPrice.landing) ^ ds.length * g ds.length none := by
  rw [avg_kept_stop fibers_landedHit hds g, miss_landedHit]

/-! ### Uniform spaces projecting onto outputs -/

section Projection

variable {X : Type} [Fintype X] (out : X → HashOutput) {c : ℕ}

theorem fibers_landedHit_comp (hb : Balanced out c) :
    Fibers (landedHit ∘ out) (outputKept ∘ out) (c * 2 ^ (hashOutputBits - viewBits)) :=
  fibers_landedHit.comp hb

theorem miss_landedHit_comp [Nonempty X] (hc : c ≠ 0) (hb : Balanced out c) :
    miss (landedHit ∘ out) = 1 - ForsPrice.landing := by
  rw [miss_comp hc hb, miss_landedHit]

/-- **Stopped kept-view law on fresh uniform points of any space with a balanced output.** -/
theorem avg_kept_landed_comp [Nonempty X] {D : Type} [Fintype D] [DecidableEq D] (hc : c ≠ 0)
    (hb : Balanced out c) {ds : List D} (hds : ds.Nodup) (g : Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → X =>
        g (kept (landedHit ∘ out) (outputKept ∘ out) (grindR (landedHit ∘ out) f ds))) =
      (1 - ForsPrice.landing) ^ ds.length * g none +
        (1 - (1 - ForsPrice.landing) ^ ds.length) * avg fun v => g (some v) := by
  rw [avg_kept (fibers_landedHit_comp out hb) hds g, miss_landedHit_comp out hc hb]

end Projection

theorem balanced_rateOutput : Balanced rateOutput (2 ^ 832) := fun y => by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_rateOutput_fiber y

/-- Accepted rates: `2^(1088 - (h + k a))` per kept view. -/
theorem fibers_landedHit_rate :
    Fibers (landedHit ∘ rateOutput) (outputKept ∘ rateOutput)
      (2 ^ 832 * 2 ^ (hashOutputBits - viewBits)) :=
  fibers_landedHit_comp rateOutput balanced_rateOutput

theorem miss_landedHit_rate : miss (landedHit ∘ rateOutput) = 1 - ForsPrice.landing :=
  miss_landedHit_comp rateOutput (by positivity) balanced_rateOutput

/-- **Stopped kept-view law on fresh 1088-bit rates.** -/
theorem avg_kept_rate {D : Type} [Fintype D] [DecidableEq D] {ds : List D} (hds : ds.Nodup)
    (g : Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → Rate => g (kept (landedHit ∘ rateOutput) (outputKept ∘ rateOutput)
        (grindR (landedHit ∘ rateOutput) f ds))) =
      (1 - ForsPrice.landing) ^ ds.length * g none +
        (1 - (1 - ForsPrice.landing) ^ ds.length) * avg fun v => g (some v) :=
  avg_kept_landed_comp rateOutput (by positivity) balanced_rateOutput hds g

/-! ### The accepted view is the FORS view of a landed transcript output -/

theorem accepted_mem_hit {D Y : Type} (hit : Y → Bool) :
    ∀ {tr : List (D × Y)} {p : D × Y}, accepted hit tr = some p → p ∈ tr ∧ hit p.2 = true
  | [], _, h => by simp [accepted] at h
  | q :: tr, p, h => by
    unfold accepted at h
    by_cases hq : hit q.2 = true
    · simp only [hq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hq⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hp⟩ := accepted_mem_hit hit h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

/-- **Bridge to `ForsPrice.View`.** A kept view `w` comes from a landed output of the transcript
whose full FORS view (index and leaves) is the landed view `keptViewEquiv w`. -/
theorem kept_landedHit_eq_some {D : Type} {tr : List (D × HashOutput)} {w : ForsPrice.View}
    (h : kept landedHit outputKept tr = some w) :
    ∃ p ∈ tr, Landed (blockIndex p.2) ∧ outputKept p.2 = w ∧
      (keptViewEquiv w).val = outputView p.2 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hm, hl⟩ := accepted_mem_hit landedHit hp
  have hl' : Landed (outputView p.2).1 := (landedHit_eq_true _).1 hl
  exact ⟨p, hm, hl', rfl, ((landed_local_iff _ _).1 ⟨hl', rfl⟩).symm⟩

end Landed

/-! ### The two keys -/

section Automated

attribute [local instance] automatedUsersKey

/-- Automated key: every output lands. -/
theorem miss_landedHit_automated : miss landedHit = 0 := by
  rw [miss_landedHit, ForsPrice.landing, show totalHeight - subtreeHeight = 0 from rfl]
  simp

/-- Automated key: one trial always keeps a uniform kept view. -/
theorem avg_kept_automated {D : Type} [Fintype D] [DecidableEq D] {ds : List D} (hds : ds.Nodup)
    (hne : ds ≠ []) (g : Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → HashOutput =>
        g (kept landedHit Quantum.Fibers.outputKept (grindR landedHit f ds))) =
      avg fun v => g (some v) := by
  rw [avg_kept fibers_landedHit hds g, miss_landedHit_automated,
    zero_pow (List.length_pos_iff.2 hne).ne', zero_mul, zero_add, tsub_zero, one_mul]

end Automated

section Standard

attribute [local instance] standardUsersKey

/-- Standard key: a trial is rejected with probability `1023/1024`. -/
theorem miss_landedHit_standard : miss landedHit = 1023 / 1024 := by
  rw [miss_landedHit, ForsPrice.landing, show totalHeight - subtreeHeight = 10 from rfl,
    show ((2 ^ 10 : ℕ) : ℝ≥0∞) = 1024 by norm_num]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [← one_div, ENNReal.div_add_div_same, show (1023 : ℝ≥0∞) + 1 = 1024 by norm_num,
    ENNReal.div_self (by norm_num) (by simp)]

/-- Standard key: the stopped kept-view law with rejection probability `1023/1024`. -/
theorem avg_kept_standard {D : Type} [Fintype D] [DecidableEq D] {ds : List D} (hds : ds.Nodup)
    (g : Option ForsPrice.View → ℝ≥0∞) :
    avg (fun f : D → HashOutput =>
        g (kept landedHit Quantum.Fibers.outputKept (grindR landedHit f ds))) =
      (1023 / 1024) ^ ds.length * g none + (1 - (1023 / 1024) ^ ds.length) * avg fun v => g (some v) := by
  rw [avg_kept fibers_landedHit hds g, miss_landedHit_standard]

end Standard

end leanSphincs.QuantumGame.Stopped

end
