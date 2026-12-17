module

public import Proof.Qrom.Assembly.WindowCut
public import Proof.Quantum.Stopped.Instrument

@[expose] public section

/-!
# Exact weights of the actual read and record ports on fresh cells

The QROM comparison runtime `runtimeR` (runtime 2 with record ports) on substates whose cell `z`
of `h` is fresh on the support (`Fresh`): a read of `z` has outcome `(some x, ·)` with total
weight exactly `|X|⁻¹` of the input, `none` with weight zero; reads elsewhere and record ports
keep every other cell fresh; record ports are lossless. Payoffs are integrated against outcome
weights by `pay`, which composes along `bind`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Stopped StaticWave GraphSigner _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Payoffs against outcome weights -/

section pay

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}

/-- The payoff `c` integrated against the outcome weights of `d` on `ρ`. -/
noncomputable def pay (d : SubInstrument A B α) (ρ : SubState A) (c : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, Cut.wt (d.post ρ a) * c a

theorem pay_eq_lintegral (d : SubInstrument A B α) (ρ : SubState A) (c : α → ℝ≥0∞) :
    letI : MeasurableSpace α := ⊤
    pay d ρ c = ∫⁻ a, c a ∂(d.outcomeMeasure ρ) := by
  let : MeasurableSpace α := ⊤
  show _ = ∫⁻ a, c a ∂(d.outcomeMeasure ρ)
  rw [DSubInstrument.outcomeMeasure, MeasureTheory.lintegral_sum_measure]
  refine tsum_congr fun a ↦ ?_
  rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac' _ measurable_from_top]
  rfl

theorem pay_bind (d : SubInstrument A B α) (k : α → SubInstrument B C β) (ρ : SubState A)
    (c : β → ℝ≥0∞) : pay (d.bind k) ρ c = ∑' a, pay (k a) (d.post ρ a) c := by
  let : MeasurableSpace β := ⊤
  rw [pay_eq_lintegral]
  erw [DSubInstrument.outcomeMeasure_bind]
  rw [MeasureTheory.lintegral_sum_measure]
  exact tsum_congr fun a ↦ (pay_eq_lintegral _ _ _).symm

theorem post_pure_self (a : α) (ρ : SubState A) :
    (SubInstrument.pure a : SubInstrument A A α).post ρ a = ρ :=
  SubState.ext (by rw [DSubInstrument.matrix_post, SubInstrument.branch_pure_self]; rfl)

theorem wt_post_pure_of_ne {a a' : α} (h : a' ≠ a) (ρ : SubState A) :
    Cut.wt ((SubInstrument.pure a : SubInstrument A A α).post ρ a') = 0 := by
  rw [Cut.wt, DSubInstrument.matrix_post, SubInstrument.branch_pure_of_ne h]
  simp

theorem pay_pure (a : α) (ρ : SubState A) (c : α → ℝ≥0∞) :
    pay (SubInstrument.pure a : SubInstrument A A α) ρ c = Cut.wt ρ * c a := by
  unfold pay
  rw [tsum_eq_single a fun b hb ↦ by rw [wt_post_pure_of_ne hb, zero_mul], post_pure_self]

theorem pay_map (d : SubInstrument A B α) (f : α → β) (ρ : SubState A) (c : β → ℝ≥0∞) :
    pay (d.map f) ρ c = pay d ρ (c ∘ f) := by
  rw [SubInstrument.map_eq_bind_pure, pay_bind]
  exact tsum_congr fun a ↦ by rw [pay_pure]; rfl

theorem pay_mono (d : SubInstrument A B α) (ρ : SubState A) {c c' : α → ℝ≥0∞}
    (h : ∀ a, c a ≤ c' a) : pay d ρ c ≤ pay d ρ c' :=
  tsum_le_tsum fun a ↦ by gcongr; exact h a

theorem pay_const_le (d : SubInstrument A B α) (ρ : SubState A) (K : ℝ≥0∞) :
    pay d ρ (fun _ ↦ K) ≤ Cut.wt ρ * K := by
  unfold pay
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact Cut.sumPost d ρ

theorem pay_le (d : SubInstrument A B α) (ρ : SubState A) {c : α → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ a, c a ≤ K) : pay d ρ c ≤ Cut.wt ρ * K :=
  (pay_mono d ρ h).trans (pay_const_le d ρ K)

theorem pay_one_of_lossless {d : SubInstrument A B α} (hd : d.Lossless) (ρ : SubState A) :
    pay d ρ (fun _ ↦ 1) = Cut.wt ρ := by
  let : MeasurableSpace α := ⊤
  rw [pay_eq_lintegral, MeasureTheory.lintegral_const, one_mul, hd.outcomeMeasure_apply_univ]
  rfl

/-- A lossless subinstrument with a single outcome keeps the whole weight. -/
theorem wt_post_unit {d : SubInstrument A B Unit} (hd : d.Lossless) (ρ : SubState A) :
    Cut.wt (d.post ρ ()) = Cut.wt ρ := by
  have h := pay_one_of_lossless hd ρ
  rwa [pay, tsum_fintype, Fintype.sum_unique, mul_one] at h

/-- A framed relabelling followed by a return keeps the weight. -/
theorem pay_frame_relabel_pure {P Q R : Type} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype R] (e : P ≃ Q) (a : α) (σ : SubState (P × R)) (c : α → ℝ≥0∞) :
    pay (((SubInstrument.relabel e).frame R).bind fun _ ↦ SubInstrument.pure a) σ c =
      Cut.wt σ * c a := by
  rw [pay_bind, tsum_fintype, Fintype.sum_unique, pay_pure,
    wt_post_unit ((SubInstrument.lossless_relabel e).frame R)]

end pay

/-! ## Freshness on the support -/

section fresh

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Cell `z` of `h` is fresh (neither recorded nor hardwired) on the support of `ρ`. -/
def Fresh {B M : Type} (z : Z) (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : Prop :=
  QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2) {s | FreshH z s} ρ

variable {M : Type}

theorem fresh_zero {B : Type} (z : Z) :
    Fresh (X := X) z (0 : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) :=
  querySupportedOn_zero _ _

theorem Fresh.tsum {B ι : Type} {z : Z} {f : ι → Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (h : ∀ i, Fresh z (f i)) : Fresh z (∑' i, f i) :=
  QuerySupportedOn.tsum h

theorem Fresh.amplify {B B' : Type} {z : Z}
    {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ} (h : Fresh z ρ) (Φ : MatrixMap B B') :
    Fresh z (Φ.amplify (HwReg X Z M) ρ) :=
  QuerySupportedOn.amplify_snd (q := fun s : HwReg X Z M ↦ s) h Φ

/-- A diagonal retain onto a set of fresh states makes the cell fresh (for any instances). -/
theorem fresh_of_retain {B : Type} {fT : Fintype (B × HwReg X Z M)}
    {dT : DecidableEq (B × HwReg X Z M)} {z : Z} {G : Set (B × HwReg X Z M)}
    (hG : ∀ a ∈ G, FreshH z a.2) (ρ : @SubState (B × HwReg X Z M) fT) :
    Fresh z (@Cut.retain _ fT dT G ρ).matrix := by
  intro i j h
  change (MatrixMap.conj (setProj G) ρ.matrix) i j ≠ 0 at h
  rw [MatrixMap.conj_apply, setProj, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  refine ⟨hG i ?_, hG j ?_⟩
  · by_contra hi
    exact h (by simp [Set.indicator_of_notMem hi])
  · by_contra hj
    exact h (by simp [Set.indicator_of_notMem hj])

variable [Fintype M] [DecidableEq M]

/-- A read of `h` at `z` keeps every other cell fresh, on basis states. -/
theorem freshH_of_readKrausH {z z' : Z} (hz : z' ≠ z) (upd : M → Option X → M)
    (r : Option X × M) {s' s : HwReg X Z M} (hK : readKrausH z upd r s' s ≠ 0)
    (hs : FreshH z' s) : FreshH z' s' := by
  simp only [readKrausH, clsKraus_apply] at hK
  split_ifs at hK with hc
  · rw [kroneckerMap_apply] at hK
    have hW : s'.2.1 = s.2.1 := by rw [hc.2]
    have hD := cellRead_apply_ne_zero (left_ne_zero_of_mul hK) z' hz
    exact ⟨by rw [hW]; exact hs.1, by rw [hD]; exact hs.2⟩
  · exact absurd rfl hK

theorem fresh_conj_readH {z z' : Z} (hz : z' ≠ z) (upd : M → Option X → M) (r : Option X × M)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (h : Fresh z' σ) :
    Fresh z' (MatrixMap.conj (hwReadKraus (.readH z upd) r) σ) :=
  QuerySupportedOn.conj h fun m' m hK hm ↦ by
    rw [hwReadKraus_readH, kroneckerMap_apply] at hK
    exact freshH_of_readKrausH hz upd r (right_ne_zero_of_mul hK) hm

/-- Support where `z` is fresh, moved to the port side of a call, is the projector fixed point
`Instrument.Free`. -/
theorem free_of_fresh {E : Type} [Fintype E] [DecidableEq E] {z : Z}
    {σ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (h : QuerySupportedOn (fun a : (Unit × HwReg X Z M) × E ↦ a.1.2) {s | FreshH z s} σ) :
    Instrument.Free z σ := by
  have hd : (1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj (X := X) (M := M) z =
      diagonal fun a : Unit × HwReg X Z M ↦ if FreshH z a.2 then 1 else 0 := by
    ext ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, freshProj, diagonal_apply,
      diagonal_apply]
    by_cases hst : s = t
    · subst hst; simp
    · rw [ite_eq_right hst, ite_eq_right fun h ↦ hst (Prod.mk.inj h).2]
  have key := QuerySupportedOn.amplify_conj_diagonal_eq_self (R := E)
    (q := fun a : Unit × HwReg X Z M ↦ a.2) (S := {s | FreshH z s})
    (d := fun a : Unit × HwReg X Z M ↦ if FreshH z a.2 then 1 else 0)
    (fun a ha ↦ ite_eq_left ha) h
  unfold Instrument.Free
  rw [hd]
  exact key

end fresh

/-! ## The ports of the comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M)

/-- The relabelled input of a call. -/
theorem fresh_queryEquivIn {B E : QReg} {z : Z} (ℓ : B ≃ Unit × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (h : Fresh z ρ) :
    Instrument.Free z ((SubInstrument.relabel (queryEquivIn ℓ (HwReg X Z (Finset S × M)))).branch
      () ρ) := by
  refine free_of_fresh ((h.branch_relabel (queryEquivIn ℓ _)).imp fun m hm ↦ ?_)
  obtain ⟨y, rfl⟩ := (queryEquivIn ℓ (HwReg X Z (Finset S × M))).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable {B E : QReg}

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
theorem sum_wt {ι A : Type} [Fintype A] (s : Finset ι) (σ : ι → SubState A) :
    ∑ i ∈ s, Cut.wt (σ i) = ENNReal.ofReal (∑ i ∈ s, (σ i).matrix.trace).re := by
  unfold Cut.wt
  rw [Complex.re_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (σ i).posSemidef.trace_re_nonneg]

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty Z] in
theorem ofReal_inv_card_mul (t : ℂ) :
    ENNReal.ofReal ((Fintype.card X : ℂ)⁻¹ * t).re =
      (Fintype.card X : ℝ≥0∞)⁻¹ * ENNReal.ofReal t.re := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- The read port of cell `z` of `h` of the comparison runtime. -/
abbrev readPort (z : Z) (upd : Finset S × M → Option X → Finset S × M) :
    (recHwSpec X Z S M).Port :=
  .inl (.inl (.inr (.readH z upd)))

/-- **Exact uniform read on a fresh cell**, summed over the memory outcome. -/
theorem sum_wt_read (z : Z) (upd : Finset S × M → Option X → Finset S × M) (x : X)
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E)
    (ρ : SubState (B × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : Fresh z ρ.matrix) :
    ∑ m : Finset S × M, Cut.wt (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd)
      E ℓ).post ρ (some x, m)) = (Fintype.card X : ℝ≥0∞)⁻¹ * Cut.wt ρ := by
  have hσ := fresh_queryEquivIn ℓ hρ
  let σ' : Matrix ((Unit × HwReg X Z (Finset S × M)) × E) ((Unit × HwReg X Z (Finset S × M)) × E) ℂ :=
    (SubInstrument.relabel (queryEquivIn ℓ (HwReg X Z (Finset S × M)))).branch () ρ.matrix
  have hs : ∑ m : Finset S × M, freshMemProj (X := X) z m = freshProj z := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [freshMemProj, freshProj, Matrix.sum_apply, ite_and]
    · simp [freshMemProj, freshProj, Matrix.sum_apply, diagonal_apply_ne _ hij]
  have hsum : ∑ m : Finset S × M, (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd)
      E ℓ).post ρ (some x, m)).matrix.trace = (Fintype.card X : ℂ)⁻¹ * ρ.matrix.trace := by
    calc _ = ∑ m : Finset S × M, (Fintype.card X : ℂ)⁻¹ *
          ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshMemProj (X := X) z m) ⊗ₖ (1 : Matrix E E ℂ)) *
            σ').trace :=
          Finset.sum_congr rfl fun m _ ↦
            trace_queryStep_readH_fresh (hwEmpty X Z) m₀ recStep z upd x m E ℓ ρ.matrix hσ
      _ = (Fintype.card X : ℂ)⁻¹ * σ'.trace := by
          rw [← Finset.mul_sum, ← trace_sum, ← Matrix.sum_mul, sum_kronecker_left,
            sum_kronecker_right, hs, Instrument.trace_free (ρ := σ') hσ]
      _ = _ := congrArg _ (SubInstrument.trace_relabel_branch_apply _ ρ.matrix)
  rw [sum_wt, hsum, ofReal_inv_card_mul]
  rfl

/-- A read of a fresh cell never returns `none`. -/
theorem wt_read_none (z : Z) (upd : Finset S × M → Option X → Finset S × M) (m : Finset S × M)
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E)
    (ρ : SubState (B × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : Fresh z ρ.matrix) :
    Cut.wt (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ).post ρ
      (none, m)) = 0 := by
  have h := trace_queryStep_readH_none_fresh (hwEmpty X Z) m₀ recStep z upd m E ℓ ρ.matrix
    (fresh_queryEquivIn ℓ hρ)
  unfold Cut.wt
  exact (congrArg (fun t : ℂ ↦ ENNReal.ofReal t.re) h).trans (by simp)

/-- A read of `h` at `z` keeps every other fresh cell fresh. -/
theorem fresh_read {z z' : Z} (hz : z' ≠ z) (upd : Finset S × M → Option X → Finset S × M)
    (r : (recHwSpec X Z S M).Result (readPort z upd))
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : Fresh z' ρ) :
    Fresh z' (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ).branch r ρ) :=
  querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) _ r
    (fun σ hσ ↦ by
      rw [show ((runtimeR (X := X) (Z := Z) m₀).step (readPort z upd)).branch r =
        MatrixMap.conj (hwReadKraus (.readH z upd) r) from
          spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r]
      exact fresh_conj_readH hz upd r hσ) E ℓ hρ

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- A record changes only the label: the databases and the hardwired cells stay. -/
theorem recKraus_ne_zero {T : Finset S} {r : Finset S × M}
    {a b : Unit × HwReg X Z (Finset S × M)} (h : recKraus (X := X) (Z := Z) T r a b ≠ 0) :
    a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 := by
  rw [recKraus, kroneckerMap_apply, clsKraus_apply] at h
  split_ifs at h with hc
  · refine ⟨?_, by rw [hc.2]⟩
    by_contra hne
    exact h (by rw [Matrix.one_apply_ne hne, mul_zero])
  · exact absurd (mul_zero _) h

/-- A record port keeps every fresh cell fresh. -/
theorem fresh_record {z : Z} (T : Finset S) (r : (recHwSpec X Z S M).Result (.inr T))
    (ℓ : B ≃ (recHwSpec X Z S M).In (.inr T) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : Fresh z ρ) :
    Fresh z (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr T) E ℓ).branch r ρ) :=
  querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) _ r
    (fun σ hσ ↦ by
      rw [show ((runtimeR (X := X) (Z := Z) m₀).step (.inr T)).branch r =
        MatrixMap.conj (recKraus T r) from recStep_branch T r]
      refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
      obtain ⟨h1, h2⟩ := recKraus_ne_zero (X := X) (Z := Z) hK
      exact ⟨by rw [h2]; exact hm.1, by rw [h1]; exact hm.2⟩) E ℓ hρ

theorem lossless_record (T : Finset S) (ℓ : B ≃ (recHwSpec X Z S M).In (.inr T) × E) :
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr T) E ℓ).Lossless :=
  lossless_queryStep _ (DSubInstrument.lossless_ofKraus _ (sum_recKraus T)) E ℓ

end runtime

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
