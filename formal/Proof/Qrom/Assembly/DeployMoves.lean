module

public import Proof.Quantum.StaticWave.Install
public import Proof.Quantum.Hybrid.View
public import Proof.Quantum.Hybrid.Grade.RecordErase

@[expose] public section

/-!
# Exact transport of diagonal masses along a classical label

A subinstrument `d` *moves* the label `lab` by `g` (`Moves`) when, from every positive
semidefinite input, the diagonal mass of the event `lab ∈ C`, summed over the outcomes, is the
input mass of `g ∘ lab ∈ C`. This is exact (no loss and no gain), and composes along `bind`.

On the comparison runtime `runtimeR`, with the label `(database, hardwired cells)` of the register:

* a record port keeps the label (`moves_recStep`);
* hardwiring cell `z` of `h` to `y` discards the database content at `z` and sets the hardwired
  cell `z` to `y` (`moves_progStep`, `putH`);
* relabellings, frames and returns keep it.

Hence the realization of a template that only discloses and programs `h` cells moves the label by
the composite of its programs (`Runs`, `runs_next`, `runs_put`, `runs_batch`); a batch of puts
whose values agree with a table `t` moves it by `stamp` (`foldl_putH`). `Moves.mass_le` turns this
into the pushforward of any pre/post events on the support, `Moves.supp` into the support law.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Deploy

open Matrix IPFunctor StaticWave GraphSigner _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker ComplexOrder

/-! ## Diagonal masses -/

section mass

variable {P ι : Type} [Fintype P]

theorem re_diag_nonneg {σ : Matrix P P ℂ} (hσ : σ.PosSemidef) (a : P) : 0 ≤ (σ a a).re :=
  (Complex.nonneg_iff.1 hσ.diag_nonneg).1

theorem tsum_sum_comm (F : ι → P → ℝ≥0∞) : ∑' i, ∑ a, F i a = ∑ a, ∑' i, F i a :=
  calc ∑' i, ∑ a, F i a = ∑' i, ∑' a, F i a := tsum_congr fun i ↦ (tsum_fintype (F i)).symm
    _ = ∑' a, ∑' i, F i a := tsum_comm
    _ = ∑ a, ∑' i, F i a := tsum_fintype _

theorem diagMass_tsum (S : Set P) {σ : ι → Matrix P P ℂ} (hs : Summable σ)
    (hσ : ∀ i, (σ i).PosSemidef) : diagMass S (∑' i, σ i) = ∑' i, diagMass S (σ i) := by
  have hh : ∀ a, HasSum (fun i ↦ σ i a a) ((∑' i, σ i) a a) := fun a ↦
    Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum a) a
  have hc : ∀ a, Summable fun i ↦ σ i a a := fun a ↦ (hh a).summable
  have he : ∀ a, ((∑' i, σ i) a a).re = ∑' i, (σ i a a).re := fun a ↦ by
    rw [← (hh a).tsum_eq, Complex.re_tsum (hc a)]
  simp only [diagMass]
  rw [tsum_sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · simp only [Set.indicator_of_mem ha]
    rw [he a, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ re_diag_nonneg (hσ i) a)
      (Complex.reCLM.summable (hc a))]
  · simp [ha]

theorem diagMass_fst {E : Type} [Fintype E] (S : Set P) (σ : Matrix (P × E) (P × E) ℂ) :
    diagMass {x : P × E | x.1 ∈ S} σ = ∑ e, diagMass S (σ.submatrix (·, e) (·, e)) := by
  simp only [diagMass]
  rw [Fintype.sum_prod_type_right]
  rfl

theorem diagMass_le_of_supp {S T Sp : Set P} {σ : Matrix P P ℂ} (hS : diagMass Spᶜ σ = 0)
    (h : ∀ a ∈ Sp, a ∈ S → a ∈ T) : diagMass S σ ≤ diagMass T σ :=
  calc diagMass S σ ≤ diagMass (T ∪ Spᶜ) σ := diagMass_mono (fun a ha ↦ by
        by_cases hp : a ∈ Sp
        · exact .inl (h a hp ha)
        · exact .inr hp) σ
    _ ≤ diagMass T σ + diagMass Spᶜ σ := diagMass_union_le T Spᶜ σ
    _ = diagMass T σ := by rw [hS, add_zero]

theorem diagMass_empty' (σ : Matrix P P ℂ) : diagMass (∅ : Set P) σ = 0 := by
  simp [diagMass]

end mass

/-! ## Moving a label -/

section moves

variable {γ : Type}

/-- `d` transports the diagonal mass of the label `labP` to `labQ`, moved by `g`, exactly. -/
def Moves {P Q α : Type} [Fintype P] [Fintype Q] (labP : P → γ) (labQ : Q → γ)
    (d : SubInstrument P Q α) (g : γ → γ) : Prop :=
  ∀ ρ : Matrix P P ℂ, ρ.PosSemidef → ∀ C : Set γ,
    ∑' a, diagMass {q | labQ q ∈ C} (d.branch a ρ) = diagMass {p | g (labP p) ∈ C} ρ

variable {P Q R α β : Type} [Fintype P] [Fintype Q] [Fintype R] {labP : P → γ} {labQ : Q → γ}
  {labR : R → γ} {g g' : γ → γ}

theorem moves_pure (lab : P → γ) (a : α) :
    Moves lab lab (SubInstrument.pure a : SubInstrument P P α) id := fun ρ _ C ↦ by
  rw [tsum_eq_single a fun b hb ↦ by
    rw [SubInstrument.branch_pure_of_ne hb, LinearMap.zero_apply]
    simp [diagMass], SubInstrument.branch_pure_self]
  rfl

theorem diagMass_relabel [DecidableEq P] [DecidableEq Q] (e : P ≃ Q)
    (he : ∀ p, labQ (e p) = labP p) (σ : Matrix P P ℂ) (C : Set γ) :
    diagMass {q | labQ q ∈ C} ((SubInstrument.relabel e).branch () σ) =
      diagMass {p | labP p ∈ C} σ := by
  rw [SubInstrument.relabel_branch_apply]
  simp only [diagMass]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : e p ∈ {q | labQ q ∈ C} ↔ p ∈ {p | labP p ∈ C} := by
    change labQ (e p) ∈ C ↔ labP p ∈ C
    rw [he]
  by_cases hm : labP p ∈ C
  · rw [Set.indicator_of_mem (hp.2 hm), Set.indicator_of_mem (show p ∈ {p | labP p ∈ C} from hm)]
    simp
  · rw [Set.indicator_of_notMem (mt hp.1 hm),
      Set.indicator_of_notMem (show p ∉ {p | labP p ∈ C} from hm)]

theorem moves_relabel [DecidableEq P] [DecidableEq Q] (e : P ≃ Q) (he : ∀ p, labQ (e p) = labP p) :
    Moves labP labQ (SubInstrument.relabel e) id := fun ρ _ C ↦ by
  rw [tsum_fintype, Fintype.sum_unique]
  exact diagMass_relabel e he ρ C

theorem Moves.bind {d : SubInstrument P Q α} {k : α → SubInstrument Q R β}
    (hd : Moves labP labQ d g) (hk : ∀ a, Moves labQ labR (k a) g') :
    Moves labP labR (d.bind k) (g' ∘ g) := fun ρ hρ C ↦ by
  have hb : ∀ c, diagMass {r | labR r ∈ C} ((d.bind k).branch c ρ) =
      ∑' a, diagMass {r | labR r ∈ C} ((k a).branch c (d.branch a ρ)) := fun c ↦ by
    have hs : Summable fun a ↦ (k a).branch c (d.branch a ρ) :=
      (d.isCPTNIFamily.comp_eval (fun a ↦ (k a).isCPTNIFamily) c).summable_apply ρ
    rw [DSubInstrument.branch_bind_apply d k c ρ]
    exact diagMass_tsum _ hs fun a ↦ (k a).posSemidef_branch_apply c (d.posSemidef_branch_apply a hρ)
  rw [tsum_congr hb, tsum_comm,
    tsum_congr fun a ↦ hk a _ (d.posSemidef_branch_apply a hρ) C]
  exact hd ρ hρ (g' ⁻¹' C)

/-- `Moves.bind` with the composite given pointwise, avoiding higher-order unification. -/
theorem Moves.bind_eq {d : SubInstrument P Q α} {k : α → SubInstrument Q R β} {g'' : γ → γ}
    (hd : Moves labP labQ d g) (hk : ∀ a, Moves labQ labR (k a) g') (hg : ∀ c, g' (g c) = g'' c) :
    Moves labP labR (d.bind k) g'' := fun ρ hρ C ↦ by
  rw [hd.bind hk ρ hρ C]
  simp only [Function.comp, hg]

theorem Moves.frame {d : SubInstrument P Q α} (h : Moves labP labQ d g) (E : Type) [Fintype E] :
    Moves (fun p : P × E ↦ labP p.1) (fun q : Q × E ↦ labQ q.1) (d.frame E) g := fun ρ hρ C ↦ by
  have hb : ∀ a e, ((d.frame E).branch a ρ).submatrix (·, e) (·, e) =
      d.branch a (ρ.submatrix (·, e) (·, e)) := fun _ _ ↦ rfl
  change ∑' a, diagMass {x : Q × E | x.1 ∈ {q | labQ q ∈ C}} _ =
    diagMass {x : P × E | x.1 ∈ {p | g (labP p) ∈ C}} ρ
  simp_rw [diagMass_fst, hb]
  rw [tsum_sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ h _ (hρ.submatrix _) C

theorem moves_conj [Fintype α] [DecidableEq P] [DecidableEq Q] (d : SubInstrument P Q α)
    (K : α → Matrix Q P ℂ) (hd : ∀ r, d.branch r = MatrixMap.conj (K r))
    (hK : ∑ r, (K r)ᴴ * K r = 1) (hl : ∀ r q p, K r q p ≠ 0 → labQ q = g (labP p)) :
    Moves labP labQ d g := fun ρ hρ C ↦ by
  set SQ : Set Q := {q | labQ q ∈ C}
  set SP : Set P := {p | g (labP p) ∈ C}
  have hc : ∀ r, setProj SQ * K r = K r * setProj SP := fun r ↦ by
    ext q p
    rw [setProj, setProj, diagonal_mul, mul_diagonal]
    by_cases h : K r q p = 0
    · simp [h]
    · have hqp : q ∈ SQ ↔ p ∈ SP := by
        change labQ q ∈ C ↔ g (labP p) ∈ C
        rw [hl r q p h]
      by_cases hq : q ∈ SQ
      · simp [Set.indicator_of_mem hq, Set.indicator_of_mem (hqp.1 hq)]
      · have hp : p ∉ SP := fun hp ↦ hq (hqp.2 hp)
        simp [hq, hp]
  have hnn : ∀ (S : Set Q) (σ : Matrix Q Q ℂ), σ.PosSemidef → 0 ≤ (setProj S * σ).trace.re :=
    fun S σ hσ ↦ by
      simp only [setProj, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ ↦ ?_
      by_cases h : a ∈ S <;> simp [h, re_diag_nonneg hσ a]
  have hpsd : ∀ r, (MatrixMap.conj (K r) ρ).PosSemidef := fun r ↦ by
    rw [MatrixMap.conj_apply]
    exact hρ.mul_mul_conjTranspose_same (K r)
  have htr : ∀ r, (setProj SQ * MatrixMap.conj (K r) ρ).trace =
      (setProj SP * ρ * ((K r)ᴴ * K r)).trace := fun r ↦ by
    rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [tsum_fintype]
  simp_rw [hd]
  rw [Finset.sum_congr rfl fun r _ ↦ (ofReal_trace_setProj_mul SQ (hpsd r)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hnn SQ _ (hpsd r), ← Complex.re_sum,
    Finset.sum_congr rfl fun r _ ↦ htr r, ← Matrix.trace_sum, ← Finset.mul_sum, hK,
    Matrix.mul_one]
  exact ofReal_trace_setProj_mul SP hρ

/-- **Pushforward of events on the support.** Every post state with label moved from a pre
state of the support `Sp` that lies in `B'` comes from a pre state in `Bp`. -/
theorem Moves.mass_le {d : SubInstrument P Q α} (h : Moves labP labQ d g) {ρ : Matrix P P ℂ}
    (hρ : ρ.PosSemidef) (a : α) {Sp Bp : Set P} (hS : diagMass Spᶜ ρ = 0) (B' : Set Q)
    (hB : ∀ p ∈ Sp, ∀ q, labQ q = g (labP p) → q ∈ B' → p ∈ Bp) :
    diagMass B' (d.branch a ρ) ≤ diagMass Bp ρ :=
  calc diagMass B' (d.branch a ρ) ≤ diagMass {q | labQ q ∈ labQ '' B'} (d.branch a ρ) :=
        diagMass_mono (S := B') (T := {q | labQ q ∈ labQ '' B'}) (fun q hq ↦ ⟨q, hq, rfl⟩) _
    _ ≤ ∑' a, diagMass {q | labQ q ∈ labQ '' B'} (d.branch a ρ) :=
        le_tsum (fun a ↦ diagMass {q | labQ q ∈ labQ '' B'} (d.branch a ρ)) a
    _ = diagMass {p | g (labP p) ∈ labQ '' B'} ρ := h ρ hρ _
    _ ≤ diagMass Bp ρ := diagMass_le_of_supp (S := {p | g (labP p) ∈ labQ '' B'}) hS
        fun p hp hm ↦ by
          obtain ⟨q, hq, he⟩ := hm
          exact hB p hp q he hq

/-- **The support law**: the post states have labels moved from the support. -/
theorem Moves.supp {d : SubInstrument P Q α} (h : Moves labP labQ d g) {ρ : Matrix P P ℂ}
    (hρ : ρ.PosSemidef) (a : α) {Sp : Set P} (hS : diagMass Spᶜ ρ = 0) :
    diagMass {q | ∀ p ∈ Sp, labQ q ≠ g (labP p)} (d.branch a ρ) = 0 :=
  nonpos_iff_eq_zero.mp ((h.mass_le hρ a hS {q | ∀ p ∈ Sp, labQ q ≠ g (labP p)} (Bp := ∅)
    fun p hp _ he hq ↦ hq p hp he).trans_eq (diagMass_empty' ρ))

end moves

/-! ## The comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M)

/-- The label of the register: the compressed databases and the hardwired cells. -/
def dw (s : HwReg X Z (Finset S × M)) : DbReg X Z × Hw X Z := (s.1, s.2.1)

/-- `d` moves the label of the runtime register (beside any register) by `g`. -/
abbrev MovesR {A B α : Type} [Fintype A] [Fintype B]
    (d : SubInstrument (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (B × (runtimeR (X := X) (Z := Z) m₀).D) α)
    (g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z) : Prop :=
  Moves (P := A × (runtimeR (X := X) (Z := Z) m₀).D) (Q := B × (runtimeR (X := X) (Z := Z) m₀).D)
    (fun a ↦ dw a.2) (fun a ↦ dw a.2) d g

/-- Hardwiring cell `z` of `h` to `y`: its database content is discarded. -/
def putH (z : Z) (y : X) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  ((Function.update c.1.1 z none, c.1.2), (Function.update c.2.1 z (some y), c.2.2))

/-- Hardwiring the cells `zs` to their values in `t`, discarding their database contents. -/
def stamp (zs : List Z) (t : Z → Option X) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  ((fun z ↦ if z ∈ zs then none else c.1.1 z, c.1.2),
    (fun z ↦ if z ∈ zs then t z else c.2.1 z, c.2.2))

theorem stamp_nil (t : Z → Option X) (c : DbReg X Z × Hw X Z) : stamp [] t c = c := by
  simp [stamp]

theorem foldl_putH {ι : Type} (f : ι → Z) (y : ι → X) (t : Z → Option X)
    (ht : ∀ i, t (f i) = some (y i)) (l : List ι) (c : DbReg X Z × Hw X Z) :
    l.foldl (fun c i ↦ putH (f i) (y i) c) c = stamp (l.map f) t c := by
  induction l generalizing c with
  | nil => exact (stamp_nil t c).symm
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    simp only [stamp, putH, List.map_cons, List.mem_cons]
    refine Prod.ext (Prod.ext (funext fun z ↦ ?_) rfl) (Prod.ext (funext fun z ↦ ?_) rfl)
    · by_cases h : z ∈ l.map f
      · simp [h]
      · by_cases hz : z = f i
        · subst hz; simp
        · simp [h, hz]
    · by_cases h : z ∈ l.map f
      · simp [h]
      · by_cases hz : z = f i
        · subst hz; simp [h, ht]
        · simp [h, hz]

theorem moves_recStep (T : Finset S) :
    MovesR m₀ ((runtimeR (X := X) (Z := Z) m₀).step (.inr T)) id := by
  refine moves_conj (α := Finset S × M) _ (recKraus T) (fun m ↦ rfl) (sum_recKraus T)
    fun m q p h ↦ ?_
  obtain ⟨u', s'⟩ := q
  obtain ⟨u, s⟩ := p
  have h2 := (one_kronecker_ne_zero h).2
  have hc := clsKraus_ne_zero_cls h2
  erw [clsKraus_apply, ite_eq_left hc] at h2
  have h1 : s'.1 = s.1 := by
    by_contra hne
    exact h2 (Matrix.one_apply_ne hne)
  change (s'.1, s'.2.1) = (s.1, s.2.1)
  rw [h1, hc.2]

theorem moves_progStep (z : Z) (y : X) :
    MovesR m₀ ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inr (.programH z y)))) (putH z y) := by
  refine moves_conj (α := Option X × Option X) _ (hwProgKraus (M := Finset S × M) (.programH z y))
    (fun r ↦ runtime2_branch m₀ (.inr (.programH z y)) r) (sum_programKrausH z y)
    fun r q p h ↦ ?_
  obtain ⟨u', s'⟩ := q
  obtain ⟨u, s⟩ := p
  have h2 := (one_kronecker_ne_zero h).2
  have hc := clsKraus_ne_zero_cls h2
  simp only [programKrausH] at h2 hc
  erw [clsKraus_apply, ite_eq_left hc] at h2
  rw [kroneckerMap_apply] at h2
  have hd := left_ne_zero_of_mul h2
  have ho := right_ne_zero_of_mul h2
  simp only [cellDiscard, Matrix.of_apply] at hd
  have hd' : s'.1.1 = Function.update s.1.1 z none := by
    by_contra hne
    exact hd (ite_eq_right fun h ↦ hne h.2)
  have ho' : s'.1.2 = s.1.2 := by
    by_contra hne
    exact ho (Matrix.one_apply_ne hne)
  change (s'.1, s'.2.1) = ((Function.update s.1.1 z none, s.1.2),
    (Function.update s.2.1.1 z (some y), s.2.1.2))
  rw [hc.2, ← hd', ← ho']

variable {A : QReg}

theorem moves_queryStep (i : (recHwSpec X Z S M).Port) (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E) {g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}
    (h : MovesR m₀ ((runtimeR (X := X) (Z := Z) m₀).step i) g) :
    MovesR m₀ (A := A) (B := QReg.of ((recHwSpec X Z S M).Out i × E))
      ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ) g := by
  intro ρ hρ C
  have hb : ∀ r, diagMass {q : QReg.of ((recHwSpec X Z S M).Out i × E) ×
        (runtimeR (X := X) (Z := Z) m₀).D | dw q.2 ∈ C}
        (((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ).branch r ρ) =
      diagMass {x : (((recHwSpec X Z S M).Out i × (runtimeR (X := X) (Z := Z) m₀).D) × E) |
        dw x.1.2 ∈ C} ((((runtimeR (X := X) (Z := Z) m₀).step i).frame E).branch r
          ((SubInstrument.relabel (queryEquivIn ℓ (runtimeR (X := X) (Z := Z) m₀).D)).branch ()
            ρ)) := fun r ↦ by
    rw [queryStep_branch_apply]
    exact diagMass_relabel _ (fun _ ↦ rfl) _ C
  rw [tsum_congr hb, h.frame E _ ((SubInstrument.relabel _).posSemidef_branch_apply () hρ) C]
  exact diagMass_relabel _ (fun _ ↦ rfl) ρ (g ⁻¹' C)

/-- The initial register of `runtimeR m₀` beside any substate: empty databases, no hardwired
cell. -/
theorem init_supp {A : Type} [Fintype A] [DecidableEq A] (σ : SubState A) :
    diagMass {a : A × (runtimeR (X := X) (Z := Z) m₀).D |
        dw a.2 ≠ ((Database.empty, Database.empty, Database.empty), hwEmpty X Z)}
      (σ.prod (runtimeR (X := X) (Z := Z) m₀).init).matrix = 0 := by
  simp only [diagMass]
  refine Finset.sum_eq_zero fun ⟨u, s⟩ _ ↦ ?_
  by_cases hs : dw s = ((Database.empty, Database.empty, Database.empty), hwEmpty X Z)
  · exact Set.indicator_of_notMem (show ¬¬dw s = _ from fun h ↦ h hs) _
  · rw [Set.indicator_of_mem (show dw s ≠ _ from hs), SubState.matrix_prod]
    erw [kroneckerMap_apply]
    have hne : s ≠ ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) :=
      fun h ↦ hs (by rw [h]; rfl)
    have h0 : (runtimeR (X := X) (Z := Z) m₀).init.matrix s s = 0 := by
      change (SubState.basis (((Database.empty, Database.empty, Database.empty), hwEmpty X Z,
        m₀) : HwReg X Z (Finset S × M))).matrix s s = 0
      rw [SubState.matrix_basis]
      exact Matrix.single_apply_of_row_ne (Ne.symm hne) _ _ _
    rw [h0, mul_zero, Complex.zero_re, ENNReal.ofReal_zero]

/-- The realization of `x` at `v` moves the label by `g` on `runtimeR m₀`. -/
def Runs {B : QReg} {α : Type} (x : QComp (tmplSpec X Z S D M good) A B α)
    (g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z) : Prop :=
  MovesR m₀ ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v x)) g

variable {B C : QReg} {α β : Type} {g g' : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}

theorem runs_pure (a : α) :
    Runs v m₀ (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) id := by
  unfold Runs
  rw [show realizeT v (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) =
    QuantumComp₂.pure a from rfl, run₂_pure]
  exact moves_pure _ a

theorem Runs.bind {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} (hx : Runs v m₀ x g)
    (hk : ∀ a, Runs v m₀ (k a) g') : Runs v m₀ (x.bind k) (g' ∘ g) := by
  unfold Runs
  erw [realizeT_bind₂, run₂_bind]
  exact Moves.bind hx hk

theorem moves_relabel_frame {P Q : QReg} (e : P ≃ Q) :
    MovesR m₀ ((SubInstrument.relabel e).frame (runtimeR (X := X) (Z := Z) m₀).D) id := by
  rw [SubInstrument.frame_relabel]
  exact moves_relabel _ fun _ ↦ rfl

theorem runs_reveal (T : Finset S)
    {k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B B α}
    (hk : ∀ m, Runs v m₀ (k (restrictTo T v, m)) g) :
    Runs v m₀ (revealThen good T k) g := by
  unfold Runs
  have he : realizeT v (revealThen good T k) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M) (.inr T) B
        (Equiv.uniqueProd B Unit).symm).bind fun m ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out (.inr T) × B)) (B := B)
            (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦
              realizeT v (k (restrictTo T v, m)) := rfl
  erw [he, run₂_query_bind]
  refine (moves_queryStep m₀ _ B _ (moves_recStep m₀ T)).bind fun m ↦ ?_
  erw [run₂_act_bind]
  exact (moves_relabel_frame m₀ _).bind fun _ ↦ hk m

theorem runs_next {γ : Type} (f : Fetch D γ) {k : γ → QComp (tmplSpec X Z S D M good) B B α}
    (hk : Runs v m₀ (k (f.get v)) g) : Runs v m₀ (f.next k) g :=
  runs_reveal v m₀ f.need fun _ ↦ hk

/-- A disclosure with no further instruction keeps the label. -/
theorem runs_tick {γ : Type} (f : Fetch D γ) :
    Runs v m₀ (f.next fun _ ↦ QuantumComp₂.pure () : QComp (tmplSpec X Z S D M good) B B Unit)
      id :=
  runs_next v m₀ f (runs_pure v m₀ ())

theorem runs_put {T₀ : Finset S} (c : RevealVals D T₀ → Z × X)
    (hp : good (.programH T₀ c)) {k : QComp (tmplSpec X Z S D M good) B B α}
    (hk : Runs v m₀ k g) :
    Runs v m₀ (progThen (.programH T₀ c) hp k)
      (g ∘ putH (c (restrictTo T₀ v)).1 (c (restrictTo T₀ v)).2) := by
  unfold Runs
  have he : realizeT v (progThen (.programH T₀ c) hp k) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (.inl (.inr (.programH (c (restrictTo T₀ v)).1 (c (restrictTo T₀ v)).2))) B
        (Equiv.uniqueProd B Unit).symm).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out
            (.inl (.inr (.programH (c (restrictTo T₀ v)).1 (c (restrictTo T₀ v)).2))) × B))
            (B := B) (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦
              realizeT v k := rfl
  erw [he, run₂_query_bind]
  refine (moves_queryStep m₀ _ B _ (moves_progStep m₀ _ _)).bind fun _ ↦ ?_
  erw [run₂_act_bind]
  exact (moves_relabel_frame m₀ _).bind fun _ ↦ hk

theorem runs_batch {ι : Type} {emit : ι → Install X Z D M good B} (G : ι → DbReg X Z × Hw X Z →
    DbReg X Z × Hw X Z) (h : ∀ i, Runs v m₀ (emit i) (G i)) (l : List ι) :
    Runs v m₀ (batch emit l) fun c ↦ l.foldl (fun c i ↦ G i c) c := by
  induction l with
  | nil => exact runs_pure v m₀ ()
  | cons i l ih => exact (h i).bind v m₀ fun _ ↦ ih

end runtime

end leanSphincs.QuantumGame.Qrom.Assembly.Deploy
