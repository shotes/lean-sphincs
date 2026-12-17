module

public import Proof.Qrpm.Parallel.MacroLane
public import Proof.Quantum.Hybrid.GradedMasked

@[expose] public section

/-!
# Counting masses along programs that run as basis maps

`cntMass n σ` is the diagonal mass of `σ` in which the basis state `a` is counted `n a` times.

A program that runs as an injective basis map `f` against a runtime whose call weights are counting
masses `cntMass (m i)` has, from every positive semidefinite state, a total weight that is again a
counting mass (`DRuns`): each call through `ℓ` counts the basis states by `m i` of their call input
(`DRuns.query`), sequencing adds the count of the continuation read through `f`
(`DRuns.bind'`), and local isometries count nothing. Different schedules of the same calls thus
have equal total weights as soon as their counting functions agree pointwise, a statement about
basis states only.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge IPFunctor

/-! ## Counting masses -/

section cnt

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The diagonal mass of `σ` counting the basis state `a` with multiplicity `n a`. -/
noncomputable def cntMass (n : α → ℕ) (σ : Matrix α α ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ a, (n a : ℝ) * (σ a a).re)

/-- The diagonal matrix of the square roots of a count. -/
noncomputable def sqrtDiag (n : α → ℕ) : Matrix α α ℂ :=
  diagonal fun a ↦ ((Real.sqrt (n a) : ℝ) : ℂ)

/-- A counting mass is the trace weight of a completely positive map. -/
theorem cntMass_eq_trace (n : α → ℕ) (σ : Matrix α α ℂ) :
    cntMass n σ = ENNReal.ofReal (MatrixMap.conj (sqrtDiag n) σ).trace.re := by
  rw [cntMass, MatrixMap.conj_apply]
  congr 1
  simp only [sqrtDiag, Matrix.trace, Matrix.diag_apply, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : ((Real.sqrt (n a) : ℝ) : ℂ) * ((Real.sqrt (n a) : ℝ) : ℂ) = ((n a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [mul_comm _ ((Real.sqrt (n a) : ℝ) : ℂ), ← mul_assoc, h, Complex.re_ofReal_mul]

theorem re_diag_nonneg {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) (a : α) : 0 ≤ (σ a a).re :=
  (Complex.nonneg_iff.mp hσ.diag_nonneg).1

theorem cntMass_zero (σ : Matrix α α ℂ) : cntMass (0 : α → ℕ) σ = 0 := by
  simp [cntMass]

theorem cntMass_add {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) (n₁ n₂ : α → ℕ) :
    cntMass (n₁ + n₂) σ = cntMass n₁ σ + cntMass n₂ σ := by
  rw [cntMass, cntMass, cntMass, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (re_diag_nonneg hσ a))
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (re_diag_nonneg hσ a)),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.add_apply, Nat.cast_add, add_mul]

theorem cntMass_finset_sum {ι : Type} (s : Finset ι) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (n : ι → α → ℕ) : cntMass (∑ i ∈ s, n i) σ = ∑ i ∈ s, cntMass (n i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cntMass_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cntMass_add hσ, ih]

theorem cntMass_congr {n n' : α → ℕ} (h : ∀ a, n a = n' a) (σ : Matrix α α ℂ) :
    cntMass n σ = cntMass n' σ := by
  rw [funext h]

/-- **Counting through an injective basis map.** -/
theorem cntMass_conj_basis {f : α → β} (hf : Function.Injective f) (n : β → ℕ)
    (σ : Matrix α α ℂ) : cntMass n (MatrixMap.conj (basisMatrix f) σ) = cntMass (n ∘ f) σ := by
  rw [cntMass, cntMass, MatrixMap.conj_apply]
  congr 1
  have he : ∀ b, (basisMatrix f * σ * (basisMatrix f)ᴴ) b b =
      ∑ a, if b = f a then σ a a else 0 := fun b ↦ by
    by_cases hb : ∃ a, b = f a
    · obtain ⟨a, rfl⟩ := hb
      have key : ∀ a', (f a = f a') ↔ a' = a := fun a' ↦ ⟨fun h ↦ (hf h).symm, fun h ↦ h ▸ rfl⟩
      simp [Matrix.mul_apply, key]
    · simp only [not_exists] at hb
      simp [Matrix.mul_apply, hb]
  simp only [he, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

theorem cntMass_relabel (e : α ≃ β) (n : β → ℕ) (σ : Matrix α α ℂ) :
    cntMass n ((SubInstrument.relabel e).branch () σ) = cntMass (n ∘ e) σ := by
  rw [SubInstrument.branch_relabel]
  exact cntMass_conj_basis e.injective n σ

theorem cntMass_traceRight {F : Type} [Fintype F] [DecidableEq F] (n : α → ℕ)
    (σ : Matrix (α × F) (α × F) ℂ) :
    cntMass n (MatrixMap.traceRight α F σ) = cntMass (fun p ↦ n p.1) σ := by
  rw [cntMass, cntMass]
  congr 1
  simp only [MatrixMap.traceRight_apply, Complex.re_sum, Finset.mul_sum, Fintype.sum_prod_type]

/-- The counting mass of the input of a call. -/
theorem cntMass_callInput {A J E D : Type} [Fintype A] [DecidableEq A] [Fintype J]
    [DecidableEq J] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] (ℓ : A ≃ J × E)
    (n : J × D → ℕ) (σ : Matrix (A × D) (A × D) ℂ) :
    cntMass n (QuantumRuntime.callInput ℓ D σ) =
      cntMass (fun a ↦ n (QuantumRuntime.queryEquivIn ℓ D a).1) σ := by
  rw [QuantumRuntime.callInput, LinearMap.comp_apply, cntMass_traceRight, cntMass_relabel]
  rfl

end cnt

/-! ## Programs that count -/

section runs

variable {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp) (m : ∀ i, sp.In i × R.D → ℕ)

/-- The counting weights of the calls. -/
noncomputable def cntW : ∀ i, Matrix (sp.In i × R.D) (sp.In i × R.D) ℂ → ℝ≥0∞ :=
  fun i ↦ cntMass (m i)

theorem cntW_eq_trace : cntW R m = fun i σ ↦
    ENNReal.ofReal (MatrixMap.conj (sqrtDiag (m i)) σ).trace.re :=
  funext fun i ↦ funext fun σ ↦ cntMass_eq_trace (m i) σ

/-- Counting weights add under sequencing of fixed-register programs. -/
theorem totalWeight_cntW_bind₂ {A B B' : QReg} {α β : Type}
    (x : QuantumComp₂ LocalSig.instruments.{0} sp A B α)
    (k : α → QuantumComp₂ LocalSig.instruments.{0} sp B B' β) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments (cntW R m) (x.bind k) ρ =
      R.totalWeight .instruments (cntW R m) x ρ +
        ∑' a, R.totalWeight .instruments (cntW R m) (k a) ((R.run₂ .instruments x).branch a ρ) := by
  rw [cntW_eq_trace]
  have hb := R.totalWeight_bind .instruments (Φ := fun i ↦ MatrixMap.conj (sqrtDiag (m i)))
    (fun i ↦ MatrixMap.isCP_conj _) x
    (fun u (p : QuantumComp₂.Leaf B α u) ↦ p.casesOn fun h a ↦ h ▸ k a) hρ
  refine hb.trans (congrArg₂ (· + ·) rfl ?_)
  rw [← (QuantumComp₂.leafEquiv B α).tsum_eq]
  rfl

/-- **A program that counts**: it runs as the injective basis map `f`, and from every positive
semidefinite state its total counting weight is the counting mass of `n`. -/
structure DRuns {A B : QReg} (x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit)
    (f : A × R.D → B × R.D) (n : A × R.D → ℕ) : Prop where
  runs : RunsAs R x f
  inj : Function.Injective f
  weight : ∀ ρ : Matrix (A × R.D) (A × R.D) ℂ, ρ.PosSemidef →
    R.totalWeight .instruments (cntW R m) x ρ = cntMass n ρ

variable {R m} {A B C : QReg}

theorem DRuns.congr {x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit}
    {f f' : A × R.D → B × R.D} {n n' : A × R.D → ℕ} (h : DRuns R m x f n)
    (hf : ∀ q, f q = f' q) (hn : ∀ q, n q = n' q) : DRuns R m x f' n' where
  runs := h.runs.congr hf
  inj := by rw [← funext hf]; exact h.inj
  weight ρ hρ := (h.weight ρ hρ).trans (cntMass_congr hn ρ)

/-- A program without calls counts nothing. -/
theorem DRuns.ofRuns {x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit}
    {f : A × R.D → B × R.D} (hx : RunsAs R x f) (hf : Function.Injective f)
    (h0 : ∀ ρ : Matrix (A × R.D) (A × R.D) ℂ, R.totalWeight .instruments (cntW R m) x ρ = 0) :
    DRuns R m x f 0 where
  runs := hx
  inj := hf
  weight ρ _ := (h0 ρ).trans (cntMass_zero ρ).symm

theorem DRuns.pure :
    DRuns R m (QuantumComp₂.pure () : QuantumComp₂ LocalSig.instruments.{0} sp A A Unit) id 0 :=
  DRuns.ofRuns runsAs_pure Function.injective_id fun ρ ↦ by
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, QuantumRuntime.totalWeight_pure]

theorem DRuns.relabel (e : A ≃ B) :
    DRuns R m (QComp.act (spec := sp) (SubInstrument.relabel e)) (Prod.map e id) 0 :=
  DRuns.ofRuns (runsAs_relabel e) (e.injective.prodMap Function.injective_id) fun ρ ↦ by
    unfold QComp.act
    erw [QuantumRuntime.totalWeight_primBind]
    exact tsum_eq_zero_iff.mpr fun _ ↦ by
      erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, QuantumRuntime.totalWeight_pure]

theorem DRuns.isoGate (f : A → B) (hf : Function.Injective f) :
    DRuns R m (isoGate.{0} (spec := sp) f hf) (Prod.map f id) 0 :=
  DRuns.ofRuns (runsAs_isoGate f hf) (hf.prodMap Function.injective_id) fun ρ ↦ by
    unfold Sponge.isoGate
    erw [QuantumRuntime.totalWeight_primBind]
    exact tsum_eq_zero_iff.mpr fun _ ↦ by
      erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, QuantumRuntime.totalWeight_pure]

/-- **Sequencing counts**: the count of the continuation is read through the basis map. -/
theorem DRuns.bind' {x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit}
    {y : QuantumComp₂ LocalSig.instruments.{0} sp B C Unit} {f : A × R.D → B × R.D}
    {g : B × R.D → C × R.D} {n₁ : A × R.D → ℕ} {n₂ : B × R.D → ℕ} (hx : DRuns R m x f n₁)
    (hy : DRuns R m y g n₂) : DRuns R m (x.bind fun _ ↦ y) (g ∘ f) (n₁ + n₂ ∘ f) where
  runs := RunsAs.bind' hx.runs hy.runs
  inj := hy.inj.comp hx.inj
  weight ρ hρ := by
    rw [totalWeight_cntW_bind₂ R m x _ hρ, tsum_fintype, Fintype.sum_unique, hx.weight ρ hρ]
    have hb : (R.run₂ .instruments x).branch default ρ = MatrixMap.conj (basisMatrix f) ρ :=
      LinearMap.congr_fun hx.runs ρ
    rw [hb, hy.weight _ ((MatrixMap.isCP_conj _).posSemidef hρ), cntMass_conj_basis hx.inj,
      cntMass_add hρ]

/-- A call of a port whose step is a basis map counts its input by the port's count. -/
theorem DRuns.query (i : sp.Port) (E : QReg) (ℓ : A ≃ sp.In i × E)
    {F : A × R.D → QReg.of (sp.Out i × E) × R.D}
    (hx : RunsAs R (QuantumComp₂.queryBind (L := LocalSig.instruments.{0}) i E ℓ
      fun _ ↦ QuantumComp₂.pure ()) F)
    (hF : Function.Injective F) :
    DRuns R m (QuantumComp₂.queryBind (L := LocalSig.instruments.{0}) i E ℓ
      fun _ ↦ QuantumComp₂.pure ()) F
      fun a ↦ m i (QuantumRuntime.queryEquivIn ℓ R.D a).1 where
  runs := hx
  inj := hF
  weight ρ _ := by
    erw [QuantumRuntime.totalWeight_queryBind]
    have h0 : ∀ r : sp.Result i, R.totalWeight .instruments (cntW R m)
        (QuantumComp₂.pure () : QuantumComp₂ LocalSig.instruments.{0} sp (QReg.of (sp.Out i × E))
          (QReg.of (sp.Out i × E)) Unit) ((R.queryStep i E ℓ).branch r ρ) = 0 := fun r ↦ by
      erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, QuantumRuntime.totalWeight_pure]
    rw [tsum_congr h0, tsum_zero, add_zero]
    exact cntMass_callInput ℓ (m i) ρ

/-- A call of a direct port whose step is a basis map counts its input by the port's count. -/
theorem DRuns.queryD {I : Type} {Rg : I → QReg} {O : QuantumRuntime (directSpec Rg)}
    {m : ∀ i, Rg i × O.D → ℕ} (i : I) (E : QReg) (ℓ : A ≃ Rg i × E)
    {F : A × O.D → QReg.of (Rg i × E) × O.D}
    (hx : RunsAs O (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := directSpec Rg)
      i E ℓ) F)
    (hF : Function.Injective F) :
    DRuns O m (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := directSpec Rg) i E ℓ) F
      fun a ↦ m i (QuantumRuntime.queryEquivIn ℓ O.D a).1 :=
  DRuns.query (R := O) (m := m) (A := A) (F := F) i E ℓ hx hF

/-- The removal of a copy by `coGate` counts nothing. -/
theorem DRuns.bind_coGate {x : QuantumComp₂ LocalSig.instruments.{0} sp A C Unit}
    {F : A × R.D → C × R.D} {n : A × R.D → ℕ} (hx : DRuns R m x F n) (g : B → C)
    (hg : Function.Injective g) (G : A × R.D → B × R.D) (hG : ∀ q, F q = Prod.map g id (G q)) :
    DRuns R m (x.bind fun _ ↦ coGate.{0} g hg) G n where
  runs := RunsAs.bind_coGate hx.runs g hg G hG
  inj := fun a b h ↦ hx.inj (by rw [hG, hG, h])
  weight ρ hρ := by
    rw [totalWeight_cntW_bind₂ R m x _ hρ, hx.weight ρ hρ]
    have h0 : ∀ σ, R.totalWeight .instruments (cntW R m)
        (coGate.{0} (spec := sp) g hg) σ = 0 := fun σ ↦ by
      unfold Sponge.coGate
      erw [QuantumRuntime.totalWeight_primBind]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, QuantumRuntime.totalWeight_pure]
    simp only [h0, tsum_zero, add_zero]

end runs

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro

end
