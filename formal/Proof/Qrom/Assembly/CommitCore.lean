module

public import Proof.Quantum.Selection.Qrpm

@[expose] public section

/-!
# Committed WOTS+C trials of a uniform table (abstract)

A uniform table `G : α → β` is read through a projection `proj : β → HashOutput` with `F` values per
output (the identity on the 256-bit digest registers of the QROM, the first 256 bits of a Keccak rate
or state in the QRPM). A key reads its trials at the cells `x 0, …, x (L - 1)`, pairwise distinct.

The key is **bad** (`KeyBad`) when

* all of its first `L` trials reject (`Rejects`), or
* **co-hit** (`Clash`): an accepted trial `c` with codeword `w` and another trial `c' ≠ c` whose
  160-bit digest is the selected digest `pack w`. Two accepted trials with one codeword, with one
  digest, or with one output are co-hits (`clash_of_decode`, `clash_of_truncate`, `clash_of_eq`).

A uniform table rejects all `L` trials with probability at most `(2047/2048)^L` (`prob_rejects_le`,
the trials are distinct cells), and a fixed ordered pair of distinct cells co-hits with probability at
most `2^-160` (`prob_pair_le`: the selected codeword fixes one digest, which at most `F · 2^96` of
the `F · 2^256` values carry). A union over the keys (`prob_exists_keyBad_le`) charges each key
`(2047/2048)^L + L² · 2^-160`; with at most `2^31` keys and `L = 2^19` the total is at most `2^-73`
(`budget_le`).
-/

open Finset ENNReal

namespace leanSphincs.QuantumGame.Qrom.Assembly.Commit

open Concrete Completeness TargetSum leanSphincs.Quantum.Selection

variable [Params]

/-! ### The events of one key -/

/-- All of the first `L` trials reject. -/
def Rejects (L : ℕ) (v : ℕ → HashOutput) : Prop :=
  ∀ c < L, decodeOutput (v c) = none

/-- **Co-hit**: another trial carries the digest of an accepted trial. -/
def Clash (L : ℕ) (v : ℕ → HashOutput) : Prop :=
  ∃ c < L, ∃ c' < L, c ≠ c' ∧ ∃ w, decodeOutput (v c) = some w ∧ truncateHash (v c') = pack w

/-- A bad key: no accepted trial, or a co-hit, among the first `L`. -/
def KeyBad (L : ℕ) (v : ℕ → HashOutput) : Prop :=
  Rejects L v ∨ Clash L v

section events

variable {L : ℕ} {v v' : ℕ → HashOutput}

theorem clash_of_decode {c c' : ℕ} (hc : c < L) (hc' : c' < L) (hne : c ≠ c') {w : Encoding}
    (h : decodeOutput (v c) = some w) (h' : decodeOutput (v c') = some w) : Clash L v :=
  ⟨c, hc, c', hc', hne, w, h, truncateHash_of_decode h'⟩

theorem clash_of_truncate {c c' : ℕ} (hc : c < L) (hc' : c' < L) (hne : c ≠ c') {w : Encoding}
    (h : decodeOutput (v c) = some w) (ht : truncateHash (v c) = truncateHash (v c')) :
    Clash L v :=
  ⟨c, hc, c', hc', hne, w, h, ht.symm.trans (truncateHash_of_decode h)⟩

theorem clash_of_eq {c c' : ℕ} (hc : c < L) (hc' : c' < L) (hne : c ≠ c') {w : Encoding}
    (h : decodeOutput (v c) = some w) (he : v c = v c') : Clash L v :=
  clash_of_truncate hc hc' hne h (congrArg truncateHash he)

theorem rejects_congr (h : ∀ c < L, v c = v' c) : Rejects L v ↔ Rejects L v' :=
  forall₂_congr fun c hc => by rw [h c hc]

theorem clash_congr (h : ∀ c < L, v c = v' c) : Clash L v ↔ Clash L v' := by
  unfold Clash
  refine exists_congr fun c => and_congr_right fun hc => exists_congr fun c' =>
    and_congr_right fun hc' => and_congr_right fun _ => exists_congr fun w => ?_
  rw [h c hc, h c' hc']

theorem keyBad_congr (h : ∀ c < L, v c = v' c) : KeyBad L v ↔ KeyBad L v' :=
  or_congr (rejects_congr h) (clash_congr h)

end events

/-! ### Fibers of the projection -/

/-- At most `2^96` outputs carry a given 160-bit digest. -/
theorem card_truncate_fiber_le (d : Digest) : #{u : HashOutput | truncateHash u = d} ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  calc _ ≤ Fintype.card Security.Prefix.High :=
        Fintype.card_le_of_injective (fun u => (splitHashOutput digestBits u.1).2)
          fun u u' e => Subtype.ext (by
            rw [← Security.Prefix.combine_split u.1, ← Security.Prefix.combine_split u'.1, u.2, u'.2]
            exact congrArg (Security.Prefix.combine d) e)
    _ = 2 ^ 96 := by
        rw [Fintype.card_bitVec, digestBits_eq]
        rfl

section fibers

variable {β : Type} [Fintype β] [DecidableEq β] (proj : β → HashOutput) (F : ℕ)
  (hfib : ∀ y, #{s | proj s = y} = F)
include hfib

/-- `|β| = 2^256 · F`. -/
theorem card_eq_of_fiber : Fintype.card β = 2 ^ 256 * F := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := proj) (t := univ) (fun _ _ => mem_univ _)]
  simp only [hfib, sum_const, card_univ, card_hashOutput, smul_eq_mul]

/-- At most `F · 2^96` values project to a given 160-bit digest. -/
theorem card_proj_truncate_le (d : Digest) :
    #{s : β | truncateHash (proj s) = d} ≤ F * 2 ^ 96 := by
  have hsub : ({s : β | truncateHash (proj s) = d} : Finset β) ⊆
      ({u : HashOutput | truncateHash u = d} : Finset HashOutput).biUnion
        fun u => ({s : β | proj s = u} : Finset β) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨proj s, hs, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ u ∈ ({u : HashOutput | truncateHash u = d} : Finset HashOutput),
          #({s : β | proj s = u} : Finset β) := card_biUnion_le
    _ = #({u : HashOutput | truncateHash u = d} : Finset HashOutput) * F := by
        rw [sum_congr rfl fun u _ => hfib u, sum_const, smul_eq_mul]
    _ ≤ 2 ^ 96 * F := Nat.mul_le_mul_right _ (card_truncate_fiber_le d)
    _ = F * 2 ^ 96 := Nat.mul_comm _ _

end fibers

section counting

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The values whose projection decodes to `w`. -/
def accepts (proj : β → HashOutput) (w : Encoding) : Finset β :=
  {s | decodeOutput (proj s) = some w}

/-- The values whose projection carries the digest `pack w`. -/
def hits (proj : β → HashOutput) (w : Encoding) : Finset β :=
  {s | truncateHash (proj s) = pack w}

theorem sum_card_accepts_le (proj : β → HashOutput) :
    ∑ w, #(accepts proj w) ≤ Fintype.card β := by
  rw [← card_biUnion]
  · exact card_le_univ _
  · intro w _ w' _ hne
    refine disjoint_left.2 fun s hs hs' => hne ?_
    rw [accepts, mem_filter] at hs hs'
    exact Option.some.inj (hs.2.symm.trans hs'.2)

/-- The co-hit count of a pair: `Σ_w |accepts w| · |hits w| · 2^160 ≤ |β|^2`. -/
theorem sum_accepts_hits_le (proj : β → HashOutput) (F : ℕ) (hfib : ∀ y, #{s | proj s = y} = F) :
    (∑ w, #(accepts proj w) * #(hits proj w)) * 2 ^ 160 ≤ Fintype.card β ^ 2 := by
  have h1 : ∑ w, #(accepts proj w) * #(hits proj w) ≤ (∑ w, #(accepts proj w)) * (F * 2 ^ 96) := by
    rw [sum_mul]
    exact sum_le_sum fun w _ => Nat.mul_le_mul_left _ (card_proj_truncate_le proj F hfib _)
  have h2 := sum_card_accepts_le proj
  have h3 := card_eq_of_fiber proj F hfib
  calc (∑ w, #(accepts proj w) * #(hits proj w)) * 2 ^ 160
      ≤ (∑ w, #(accepts proj w)) * (F * 2 ^ 96) * 2 ^ 160 := Nat.mul_le_mul_right _ h1
    _ ≤ Fintype.card β * (F * 2 ^ 96) * 2 ^ 160 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    _ = Fintype.card β * (2 ^ 256 * F) := by ring
    _ = Fintype.card β ^ 2 := by rw [← h3, sq]

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Two distinct cells: `#{G | G a ∈ A ∧ G b ∈ B} = |A| · |B| · |β|^(|α| - 2)`. -/
theorem card_pair_mem {a b : α} (hab : a ≠ b) (A B : Finset β) :
    #{G : α → β | G a ∈ A ∧ G b ∈ B} = #A * #B * Fintype.card β ^ (Fintype.card α - 2) := by
  let S : α → Finset β := fun z => if z = a then A else if z = b then B else univ
  have hset : ({G : α → β | G a ∈ A ∧ G b ∈ B} : Finset (α → β)) = Fintype.piFinset S := by
    ext G
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨ha, hb⟩ z
      by_cases hza : z = a
      · subst hza
        simpa using ha
      · by_cases hzb : z = b
        · subst hzb
          simpa [hza] using hb
        · simp [hza, hzb]
    · intro h
      exact ⟨by simpa using h a, by simpa [Ne.symm hab] using h b⟩
  have hb : b ∈ (univ : Finset α) \ {a} := by simp [Ne.symm hab]
  have hrest : ∀ z ∈ ((univ : Finset α) \ {a}) \ {b}, #(S z) = Fintype.card β := by
    intro z hz
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hz
    simp [S, hz.1, hz.2]
  have hcard : #(((univ : Finset α) \ {a}) \ {b}) = Fintype.card α - 2 := by
    have e : ((univ : Finset α) \ {a}) \ {b} = univ \ {a, b} := by
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_singleton, mem_insert, not_or]
    rw [e, card_univ_sdiff, card_pair hab]
  rw [hset, Fintype.card_piFinset,
    prod_eq_mul_prod_sdiff_singleton a _ (fun h => absurd (mem_univ a) h),
    prod_eq_mul_prod_sdiff_singleton b _ (fun h => absurd hb h), prod_congr rfl hrest, prod_const,
    hcard]
  simp [S, Ne.symm hab, mul_assoc]

theorem two_le_card {a b : α} (hab : a ≠ b) : 2 ≤ Fintype.card α := by
  have := card_le_univ ({a, b} : Finset α)
  rwa [card_pair hab] at this

end counting

/-! ### Probabilities -/

section prob

variable {Ω : Type} [Fintype Ω] [SampleableType Ω]

theorem prob_or_le (p q : Ω → Prop) :
    Pr{let ω ← $ᵗ Ω}[p ω ∨ q ω] ≤ Pr{let ω ← $ᵗ Ω}[p ω] + Pr{let ω ← $ᵗ Ω}[q ω] := by
  classical
  simp only [SampleableType.prEvent_uniformSample]
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [filter_or]
  exact_mod_cast card_union_le _ _

theorem prob_false_eq : Pr{let _ω ← $ᵗ Ω}[False] = 0 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  simp

end prob

section table

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [SampleableType (α → β)] [Nonempty β] (proj : β → HashOutput) (F : ℕ)
  (hfib : ∀ y, #{s | proj s = y} = F)
include hfib

/-- **A pair of distinct cells co-hits with probability at most `2^-160`.** -/
theorem prob_pair_le {a b : α} (hab : a ≠ b) :
    Pr{let G ← $ᵗ (α → β)}[∃ w, decodeOutput (proj (G a)) = some w ∧
      truncateHash (proj (G b)) = pack w] ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fun]
  set S := ∑ w, #(accepts proj w) * #(hits proj w)
  have hsub : ({G : α → β | ∃ w, decodeOutput (proj (G a)) = some w ∧
      truncateHash (proj (G b)) = pack w} : Finset (α → β)) ⊆
      univ.biUnion fun w => ({G : α → β | G a ∈ accepts proj w ∧ G b ∈ hits proj w} :
        Finset (α → β)) := by
    intro G hG
    obtain ⟨w, h1, h2⟩ := (mem_filter.1 hG).2
    exact mem_biUnion.2 ⟨w, mem_univ _, mem_filter.2 ⟨mem_univ _,
      mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩⟩
  have hcount : #({G : α → β | ∃ w, decodeOutput (proj (G a)) = some w ∧
      truncateHash (proj (G b)) = pack w} : Finset (α → β)) ≤
      S * Fintype.card β ^ (Fintype.card α - 2) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]
    exact sum_le_sum fun w _ => (card_pair_mem hab _ _).le
  have hnum := sum_accepts_hits_le proj F hfib
  have hα := two_le_card hab
  have hβ : 0 < Fintype.card β := Fintype.card_pos
  have key : S * Fintype.card β ^ (Fintype.card α - 2) * 2 ^ 160 ≤
      1 * Fintype.card β ^ Fintype.card α := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hα
    rw [hr, Nat.add_sub_cancel_left, one_mul, pow_add]
    calc S * Fintype.card β ^ r * 2 ^ 160 = S * 2 ^ 160 * Fintype.card β ^ r := by ring
      _ ≤ Fintype.card β ^ 2 * Fintype.card β ^ r := Nat.mul_le_mul_right _ hnum
  calc (#({G : α → β | ∃ w, decodeOutput (proj (G a)) = some w ∧
        truncateHash (proj (G b)) = pack w} : Finset (α → β)) : ℝ≥0∞) /
        ((Fintype.card β ^ Fintype.card α : ℕ) : ℝ≥0∞)
      ≤ ((S * Fintype.card β ^ (Fintype.card α - 2) : ℕ) : ℝ≥0∞) /
          ((Fintype.card β ^ Fintype.card α : ℕ) : ℝ≥0∞) := by
        gcongr
    _ ≤ ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 160 : ℕ) : ℝ≥0∞) :=
        div_le_div_of_nat (pow_pos hβ _).ne' (by positivity) key
    _ = ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        rw [Nat.cast_one, one_div]
        norm_cast

/-- **All `L` distinct trials reject with probability at most `(2047/2048)^L`.** -/
theorem prob_rejects_le {L : ℕ} (x : ℕ → α) (hx : ∀ c < L, ∀ c' < L, x c = x c' → c = c') :
    Pr{let G ← $ᵗ (α → β)}[Rejects L fun c => proj (G (x c))] ≤ ((2047 : ℝ≥0∞) / 2048) ^ L := by
  classical
  have hX : #((range L).image x) = L := by
    rw [card_image_of_injOn, card_range]
    intro c hc c' hc' h
    exact hx c (mem_range.1 hc) c' (mem_range.1 hc') h
  have h := leanSphincs.Quantum.Sampling.prob_allIn_fun ((range L).image x) (badStates proj)
  rw [hX] at h
  refine (prob_mono_uniform fun G hG => ?_).trans (h.le.trans
    (pow_le_pow_left₀ zero_le (badStates_div_le proj F hfib) _))
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
  exact mem_filter.2 ⟨mem_univ _, hG c (mem_range.1 hc)⟩

/-- **One key**: bad with probability at most `(2047/2048)^L + L² · 2^-160`. -/
theorem prob_keyBad_le {L : ℕ} (x : ℕ → α) (hx : ∀ c < L, ∀ c' < L, x c = x c' → c = c') :
    Pr{let G ← $ᵗ (α → β)}[KeyBad L fun c => proj (G (x c))] ≤
      ((2047 : ℝ≥0∞) / 2048) ^ L + ((L * L : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  refine (prob_or_le _ _).trans (add_le_add (prob_rejects_le proj F hfib x hx) ?_)
  have hpair : ∀ c ∈ range L, ∀ c' ∈ range L,
      Pr{let G ← $ᵗ (α → β)}[c ≠ c' ∧ ∃ w, decodeOutput (proj (G (x c))) = some w ∧
        truncateHash (proj (G (x c'))) = pack w] ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    intro c hc c' hc'
    by_cases hne : c = c'
    · exact ((prob_mono_uniform (q := fun _ => False) fun G hG => hG.1 hne).trans_eq
        (prob_false_eq (Ω := α → β))).trans zero_le
    · have hab : x c ≠ x c' := fun h => hne (hx c (mem_range.1 hc) c' (mem_range.1 hc') h)
      exact (prob_mono_uniform fun G hG => hG.2).trans (prob_pair_le proj F hfib hab)
  calc Pr{let G ← $ᵗ (α → β)}[Clash L fun c => proj (G (x c))]
      ≤ Pr{let G ← $ᵗ (α → β)}[∃ c ∈ range L, ∃ c' ∈ range L, c ≠ c' ∧
          ∃ w, decodeOutput (proj (G (x c))) = some w ∧ truncateHash (proj (G (x c'))) = pack w] :=
        prob_mono_uniform fun G hG => by
          obtain ⟨c, hc, c', hc', hne, w, h1, h2⟩ := hG
          exact ⟨c, mem_range.2 hc, c', mem_range.2 hc', hne, w, h1, h2⟩
    _ ≤ ∑ c ∈ range L, Pr{let G ← $ᵗ (α → β)}[∃ c' ∈ range L, c ≠ c' ∧
          ∃ w, decodeOutput (proj (G (x c))) = some w ∧ truncateHash (proj (G (x c'))) = pack w] :=
        prob_exists_le_sum _ _
    _ ≤ ∑ c ∈ range L, ∑ c' ∈ range L, Pr{let G ← $ᵗ (α → β)}[c ≠ c' ∧
          ∃ w, decodeOutput (proj (G (x c))) = some w ∧ truncateHash (proj (G (x c'))) = pack w] :=
        sum_le_sum fun c _ => prob_exists_le_sum _ _
    _ ≤ ∑ _c ∈ range L, ∑ _c' ∈ range L, ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
        sum_le_sum fun c hc => sum_le_sum fun c' hc' => hpair c hc c' hc'
    _ = ((L * L : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Union over the keys.** -/
theorem prob_exists_keyBad_le {L : ℕ} {κ : Type} (K : Finset κ) (x : κ → ℕ → α)
    (hx : ∀ k ∈ K, ∀ c < L, ∀ c' < L, x k c = x k c' → c = c') :
    Pr{let G ← $ᵗ (α → β)}[∃ k ∈ K, KeyBad L fun c => proj (G (x k c))] ≤
      (#K : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ L + ((L * L : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  refine (prob_exists_le_sum K _).trans ?_
  refine (sum_le_sum fun k hk => prob_keyBad_le proj F hfib (x k) (hx k hk)).trans ?_
  rw [sum_const, nsmul_eq_mul]

end table

/-! ### The numbers at the cutoff -/

/-- `2^31 · (2047/2048)^(2^19) ≤ 2^-75`, from the automated profile's certificate. -/
theorem rate_le : (2 : ℝ≥0∞) ^ 31 * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ := by
  have h := automated_nat
  have hnat : 2 ^ 31 * 2047 ^ (2 ^ 19) * 2 ^ 75 ≤ 2048 ^ (2 ^ 19) := by
    generalize (2047 : ℕ) ^ 2 ^ 19 = X at h ⊢
    generalize (2048 : ℕ) ^ 2 ^ 19 = Y at h ⊢
    have hB' : ∀ e, 106 ≤ e → (2 : ℕ) ^ 106 ≤ 2 ^ e := fun _ he ↦ Nat.pow_le_pow_right (by norm_num) he
    have hB := hB' 337 (by norm_num)
    generalize (2 : ℕ) ^ 337 = B at h hB
    calc 2 ^ 31 * X * 2 ^ 75 = X * 2 ^ 106 := by ring
      _ ≤ X * ((2 ^ 30 + 2 ^ 25 + 2 ^ 20) * B) :=
          Nat.mul_le_mul_left _ (hB.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      _ = (2 ^ 30 + 2 ^ 25 + 2 ^ 20) * X * B := by ring
      _ ≤ Y := h
  have := mul_div_pow_le_of_nat (by decide) hnat
  unfold selectionCutoff
  exact_mod_cast this

/-- `2^31 · 2^38 · 2^-160 ≤ 2^-75`. -/
theorem pair_budget_le :
    (2 : ℝ≥0∞) ^ 31 * (((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤
      ((2 : ℝ≥0∞) ^ 75)⁻¹ := by
  have e : ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) = 2 ^ 38 := by
    unfold selectionCutoff
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have ht : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top
  rw [e, ← mul_assoc, ← pow_add, ENNReal.inv_pow, ENNReal.inv_pow]
  calc (2 : ℝ≥0∞) ^ (31 + 38) * 2⁻¹ ^ 160 = (2 * 2⁻¹) ^ 69 * 2⁻¹ ^ 91 := by
        rw [mul_pow, mul_assoc, ← pow_add]
    _ = 2⁻¹ ^ 91 := by rw [ht, one_pow, one_mul]
    _ ≤ 2⁻¹ ^ 75 := pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)

/-- **The budget**: at most `2^31` keys, each charged `(2047/2048)^(2^19) + 2^38 · 2^-160`, cost
at most `2^-73`. -/
theorem budget_le {k : ℕ} (hk : k ≤ 2 ^ 31) :
    (k : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
      ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤
      ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  have hk' : (k : ℝ≥0∞) ≤ 2 ^ 31 := by exact_mod_cast hk
  have ht : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top
  have h2 : 2 * ((2 : ℝ≥0∞) ^ 75)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow]
    calc (2 : ℝ≥0∞) * 2⁻¹ ^ 75 = (2 * 2⁻¹) * 2⁻¹ ^ 74 := by rw [mul_assoc, ← pow_succ']
      _ = 2⁻¹ ^ 74 := by rw [ht, one_mul]
      _ ≤ 2⁻¹ ^ 73 := pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
  calc (k : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
        ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)
      ≤ 2 ^ 31 * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
          ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
        gcongr
    _ = 2 ^ 31 * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
          2 ^ 31 * (((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        mul_add _ _ _
    _ ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ := add_le_add rate_le pair_budget_le
    _ = 2 * ((2 : ℝ≥0∞) ^ 75)⁻¹ := (two_mul _).symm
    _ ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ := h2

end leanSphincs.QuantumGame.Qrom.Assembly.Commit

end
