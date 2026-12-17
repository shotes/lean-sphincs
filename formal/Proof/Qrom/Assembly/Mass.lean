module

public import Proof.Quantum.Stopped.StructureMass
public import Proof.Quantum.Codec.Rom

@[expose] public section

/-!
# QROM hidden mass: one source per structural cell

The joint structural mass of `Stopped.StructureMass` charges every dependency of the addressed
position (`sum_queryWeight_secret_le`, `κ = ∑ₛ' |carry| / |Y|`), so a WOTS public-key compression
with 40 dependencies would cost 40 units. A query matches the cell of a position only if it
matches **every** dependency the cell carries, so one unrevealed dependency suffices as the source.
The source is read off the queried input and its label alone (`srcOne`: the addressed position's
chosen unrevealed dependency), so the adaptive view lemma (`sum_queryWeight_view_le`) applies with a
single source per call.

* `sum_queryWeight_secret_one_le`: under the lazy-sampling property, if every carried set has at most
  `c` values, the hidden masses add up over the table values to at most `c / |Y|` times the traces,
  whatever the arity of the positions; `sum_range_queryWeight_secret_one_le` over `n` calls;
  `avg_queryWeight_secret_one_le` on average over the uniform table.
* **The 256-bit XOR digest.** A projection of `DigestResponse` determining the low `160`
  coordinates has fibers of at most `2^96` responses (`card_fiber_le`); the 20-byte truncation of
  the honest byte reading (`low20 y = (bytesLE 32 ((bitsEquiv 256).symm y)).take 20`) is one
  (`low20_bit`). Hence `hiddenRate = 2^-160` per call
  (`sum_queryWeight_secret_digest_le`, `sum_range_queryWeight_secret_digest_le`,
  `avg_queryWeight_secret_digest_le`) for any ranked table over `DigestResponse` whose cells carry
  the 20-byte truncation of every dependency, at any rank and arity.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.Qrom.Mass

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
open _root_.Quantum.Qrom QuantumBridge Stopped

/-! ## One source per call -/

section one

variable {Pos D Y : Type} (T : RankedTable Pos D Y)

open scoped Classical in
/-- One dependency of `s` outside the revealed set `R`, if any. -/
noncomputable def pick (R : Finset Pos) (s : Pos) : Finset Pos :=
  if h : ∃ s' ∈ T.deps s, s' ∉ R then {h.choose} else ∅

theorem card_pick_le (R : Finset Pos) (s : Pos) : (pick T R s).card ≤ 1 := by
  unfold pick
  split
  · simp
  · simp

/-- **The source of a counted input**: one unrevealed dependency of the position its cell
addresses. It reads the input and its label only, never the table values. -/
noncomputable def srcOne {ι : Type*} {α : ι → Type*} (cellAt : ∀ i, α i → Option D)
    (lab : ∀ i, α i → Finset Pos) (i : ι) (p : α i) : Finset Pos :=
  ((cellAt i p).bind T.addr).elim ∅ (pick T (lab i p))

theorem card_srcOne_le {ι : Type*} {α : ι → Type*} (cellAt : ∀ i, α i → Option D)
    (lab : ∀ i, α i → Finset Pos) (i : ι) (p : α i) : (srcOne T cellAt lab i p).card ≤ 1 := by
  unfold srcOne
  cases (cellAt i p).bind T.addr with
  | none => simp
  | some s => exact card_pick_le T _ s

variable [Fintype Pos] [DecidableEq Pos] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **The joint structural mass, one source per call.** Under the lazy-sampling property for the
label `lab`, let `cellAt i p` be the cell counted at the input `p` of port `i` (none outside the
ports `P`), let the cell of `s` carry the value of each dependency `s'` in `carry (cell s v) s'`, and
let every carried set have at most `c` values. Then the masses of the inputs counting the cell of a
position with a secret dependency add up over the table values to at most `c / |Y|` times the
traces, for positions of any arity. -/
theorem sum_queryWeight_secret_one_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carry : D → Pos → Finset Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, v s' ∈ carry (T.cell s v) s') (c : ℕ)
    (hc : ∀ z s', (carry z s').card ≤ c) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      c * (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  refine sum_queryWeight_view_le (D := fun _ : Pos ↦ Y) R I lab x ρ hρ j P hview
    (fun v ↦ T.secretSet cellAt (fun _ p ↦ lab p.2) v) (fun v i hi ↦ ?_)
    (srcOne T cellAt (fun _ p ↦ lab p.2))
    (fun i p s' _ ↦ (cellAt i p).elim ∅ fun z ↦ carry z s') (fun _ _ _ _ _ ↦ rfl)
    (fun v i p hp ↦ ?_) _ (fun i p v ↦ ?_)
  · ext p
    simp [RankedTable.secretSet, hcell i p hi]
  · obtain ⟨s, hc, s', hs', hk⟩ := hp
    have hex : ∃ s' ∈ T.deps s, s' ∉ lab p.2 :=
      ⟨s', hs', fun hm ↦ hk (RankedTable.Known.revealed (Finset.mem_coe.mpr hm))⟩
    have hsrc : srcOne T cellAt (fun _ p ↦ lab p.2) i p = {hex.choose} := by
      simp only [srcOne, hc, Option.bind_some, T.addr_cell, Option.elim_some, pick, dite_eq_left hex]
    refine ⟨hex.choose, by rw [hsrc]; exact Finset.mem_singleton_self _,
      hex.choose_spec.2, ?_⟩
    simp only [hc, Option.elim_some]
    exact hcarry s v _ hex.choose_spec.1
  · have hF : ∀ s' ∈ srcOne T cellAt (fun _ p ↦ lab p.2) i p,
        (((cellAt i p).elim ∅ fun z ↦ carry z s').card : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞)⁻¹ ≤ c * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      intro s' _
      gcongr
      cases cellAt i p with
      | none => simp
      | some z => exact_mod_cast hc z s'
    refine (Finset.sum_le_card_nsmul _ _ _ hF).trans ?_
    rw [nsmul_eq_mul]
    calc ((srcOne T cellAt (fun _ p ↦ lab p.2) i p).card : ℝ≥0∞) *
          (c * (Fintype.card Y : ℝ≥0∞)⁻¹)
        ≤ 1 * (c * (Fintype.card Y : ℝ≥0∞)⁻¹) := by
          gcongr
          exact_mod_cast card_srcOne_le T cellAt _ i p
      _ = _ := one_mul _

/-- **One source per call over the first `n` calls**: `n c / |Y|` times the traces. -/
theorem sum_range_queryWeight_secret_one_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef) (n : ℕ)
    (P : spec.Port → Prop) (hview : ∀ j < n, ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carry : D → Pos → Finset Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, v s' ∈ carry (T.cell s v) s') (c : ℕ)
    (hc : ∀ z s', (carry z s').card ≤ c) :
    ∑ j ∈ Finset.range n, ∑ v,
        R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      n * (c * (Fintype.card Y : ℝ≥0∞)⁻¹) * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  calc _ ≤ ∑ _j ∈ Finset.range n,
          c * (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ v, ENNReal.ofReal (ρ v).trace.re :=
        Finset.sum_le_sum fun j hj ↦ sum_queryWeight_secret_one_le T R I lab x ρ hρ j P
          (hview j (Finset.mem_range.mp hj)) cellAt hcell carry hcarry c hc
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- From a per-family sum bound to the uniform average: initial states of trace at most `1`. -/
theorem avg_le_of_sum_trace_le {f : (Pos → Y) → ℝ≥0∞} {κ : ℝ≥0∞}
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1)
    (h : ∑ v, f v ≤ κ * ∑ v, ENNReal.ofReal (ρ v).trace.re) :
    (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ∑ v, f v ≤ κ := by
  have hc0 : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htr : ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ Fintype.card (Pos → Y) := by
    calc ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ ∑ _v : Pos → Y, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun v _ ↦ hρ1 v
      _ = Fintype.card (Pos → Y) := by simp
  calc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ∑ v, f v
      ≤ (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * (κ * Fintype.card (Pos → Y)) := by
        gcongr
        exact h.trans (by gcongr)
    _ = κ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hc0 hct, mul_one]

/-- **One source per call, on average over the uniform table**: at most `c / |Y|`. -/
theorem avg_queryWeight_secret_one_le (lab : R.D → Finset Pos)
    (x : (Pos → Y) → QuantumComp L spec Ω A)
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1) (j : ℕ)
    (P : spec.Port → Prop) (hview : ViewByOn (D := fun _ : Pos ↦ Y) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carry : D → Pos → Finset Y)
    (hcarry : ∀ s v, ∀ s' ∈ T.deps s, v s' ∈ carry (T.cell s v) s') (c : ℕ)
    (hc : ∀ z s', (carry z s').card ≤ c) :
    (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
        ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      c * (Fintype.card Y : ℝ≥0∞)⁻¹ :=
  avg_le_of_sum_trace_le R ρ hρ1
    (sum_queryWeight_secret_one_le T R I lab x ρ hρ j P hview cellAt hcell carry hcarry c hc)

end one

/-! ## The 256-bit XOR digest -/

/-- The high `96` coordinates of a response. -/
def high (y : DigestResponse) : Bits 96 := fun j ↦ y ⟨160 + j.val, by omega⟩

/-- **Fibers of a low-bit projection.** A projection of the responses determining their low `160`
coordinates has at most `2^96` responses in each fiber. -/
theorem card_fiber_le {W : Type} [DecidableEq W] (proj : DigestResponse → W)
    (hproj : ∀ y y', proj y = proj y' → ∀ i : Fin 256, i.val < 160 → y i = y' i) (w : W) :
    (Finset.univ.filter fun y ↦ proj y = w).card ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective (fun y : {y // proj y = w} ↦ high y.1) ?_).trans
    (card_bits 96).le
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ he
  simp only at he
  apply Subtype.ext
  funext i
  by_cases hi : i.val < 160
  · exact hproj y y' (hy.trans hy'.symm) i hi
  · have := congrFun he ⟨i.val - 160, by omega⟩
    simp only [high] at this
    rwa [show (⟨160 + (i.val - 160), by omega⟩ : Fin 256) = i from Fin.ext (by simp; omega)]
      at this

/-- The first 20 bytes of the honest reading of a response: what a structural cell carries of each
dependency. -/
def low20 (y : DigestResponse) : List UInt8 :=
  (bytesLE 32 ((bitsEquiv 256).symm y)).take 20

theorem zmod2_eq_of_decide {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) : a = b := by
  revert a b
  decide

theorem low20_testBit (z : DigestResponse) (i : Fin 256) (hi : i.val < 160) :
    ((low20 z).getD (i.val / 8) 0).toNat.testBit (i.val % 8) = decide (z i = 1) := by
  have hb : i.val / 8 < 20 := by omega
  have hj : i.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h1 : (low20 z).getD (i.val / 8) 0 =
      (bytesLE 32 ((bitsEquiv 256).symm z)).getD (i.val / 8) 0 := by
    simp only [low20, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb]
  have h2 : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  have h3 := leanSphincs.Quantum.Codec.testBit_bytesLE (n := 32) ((bitsEquiv 256).symm z)
    (i := i.val / 8) (j := i.val % 8) (by omega) hj
  rw [h2] at h3
  rw [h1, h3, getLsbD_bitsEquiv_symm 256 z i.val i.isLt]

/-- **The 20-byte truncation determines the low 160 coordinates.** -/
theorem low20_bit {y y' : DigestResponse} (h : low20 y = low20 y') (i : Fin 256)
    (hi : i.val < 160) : y i = y' i := by
  have hy := low20_testBit y i hi
  rw [h] at hy
  exact zmod2_eq_of_decide (hy.symm.trans (low20_testBit y' i hi))

/-- **The carried set of a dependency**: the responses with the carried truncation. -/
def carry20 {D Pos : Type} (carried : D → Pos → List UInt8) (z : D) (s' : Pos) :
    Finset DigestResponse :=
  Finset.univ.filter fun y ↦ low20 y = carried z s'

theorem card_carry20_le {D Pos : Type} (carried : D → Pos → List UInt8) (z : D) (s' : Pos) :
    (carry20 carried z s').card ≤ 2 ^ 96 :=
  card_fiber_le low20 (fun _ _ h ↦ low20_bit h) _

/-- **The hidden rate of a call**: `2^-160`. -/
noncomputable def hiddenRate : ℝ≥0∞ := (2 ^ 160 : ℝ≥0∞)⁻¹

theorem rate_eq : ((2 ^ 96 : ℕ) : ℝ≥0∞) * (Fintype.card DigestResponse : ℝ≥0∞)⁻¹ = hiddenRate := by
  rw [card_bits, hiddenRate, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 256 = 2 ^ 96 * 2 ^ 160 by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

section digest

variable {Pos D : Type} (T : RankedTable Pos D DigestResponse) [Fintype Pos] [DecidableEq Pos]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **The QROM hidden mass of one call**: for a ranked table over the 256-bit XOR responses whose
cells carry the 20-byte truncation of each dependency (`carried`), the masses of the inputs counting
the cell of a position with a secret dependency add up over the table values to at most `2^-160`
times the traces, at any rank and arity. -/
theorem sum_queryWeight_secret_digest_le (lab : R.D → Finset Pos)
    (x : (Pos → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Pos → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (j : ℕ) (P : spec.Port → Prop)
    (hview : ViewByOn (D := fun _ : Pos ↦ DigestResponse) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carried : D → Pos → List UInt8)
    (hcarried : ∀ s v, ∀ s' ∈ T.deps s, carried (T.cell s v) s' = low20 (v s')) :
    ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
        (x v) (ρ v) j ≤
      hiddenRate * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  have h := sum_queryWeight_secret_one_le T R I lab x ρ hρ j P hview cellAt hcell
    (carry20 carried) (fun s v s' hs' ↦ by simp [carry20, hcarried s v s' hs'])
    (2 ^ 96) (card_carry20_le carried)
  rwa [rate_eq] at h

/-- **The QROM hidden mass over the first `n` calls**: `n · 2^-160` times the traces. -/
theorem sum_range_queryWeight_secret_digest_le (lab : R.D → Finset Pos)
    (x : (Pos → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Pos → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (n : ℕ) (P : spec.Port → Prop)
    (hview : ∀ j < n, ViewByOn (D := fun _ : Pos ↦ DigestResponse) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carried : D → Pos → List UInt8)
    (hcarried : ∀ s v, ∀ s' ∈ T.deps s, carried (T.cell s v) s' = low20 (v s')) :
    ∑ j ∈ Finset.range n, ∑ v,
        R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      n * hiddenRate * ∑ v, ENNReal.ofReal (ρ v).trace.re := by
  have h := sum_range_queryWeight_secret_one_le T R I lab x ρ hρ n P hview cellAt hcell
    (carry20 carried) (fun s v s' hs' ↦ by simp [carry20, hcarried s v s' hs'])
    (2 ^ 96) (card_carry20_le carried)
  rwa [rate_eq] at h

/-- **The QROM hidden mass on average over the uniform table**: at most `2^-160` per call. -/
theorem avg_queryWeight_secret_digest_le (lab : R.D → Finset Pos)
    (x : (Pos → DigestResponse) → QuantumComp L spec Ω A)
    (ρ : (Pos → DigestResponse) → Matrix (A × R.D) (A × R.D) ℂ) (hρ : ∀ v, (ρ v).PosSemidef)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1) (j : ℕ) (P : spec.Port → Prop)
    (hview : ViewByOn (D := fun _ : Pos ↦ DigestResponse) R I P lab x ρ j)
    (cellAt : ∀ i, spec.In i × R.D → Option D) (hcell : ∀ i p, ¬ P i → cellAt i p = none)
    (carried : D → Pos → List UInt8)
    (hcarried : ∀ s v, ∀ s' ∈ T.deps s, carried (T.cell s v) s' = low20 (v s')) :
    (Fintype.card (Pos → DigestResponse) : ℝ≥0∞)⁻¹ *
        ∑ v, R.queryWeight I (fun i ↦ diagMass (T.secretSet cellAt (fun _ p ↦ lab p.2) v i))
          (x v) (ρ v) j ≤
      hiddenRate :=
  avg_le_of_sum_trace_le R ρ hρ1
    (sum_queryWeight_secret_digest_le T R I lab x ρ hρ j P hview cellAt hcell carried hcarried)

end digest

end leanSphincs.QuantumGame.Qrom.Mass

end
