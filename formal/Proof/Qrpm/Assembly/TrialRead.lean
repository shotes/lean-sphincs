module

public import Proof.Qrpm.Assembly.TrialVal
public import Proof.Qrpm.Assembly.LiveMass

@[expose] public section

/-!
# One read port of the record runtime, beside a held register

A read call of the signer is the read port beside the held register `B` (relabelled as
`Unit × B`), followed by the relabelling back (`join`). This file records, for the record runtime
`runtimeR m₀`:

* the support of the database moves along the Kraus operators of the read (`supp_qpost`), in
  particular a read of `k` keeps every other `k` cell fresh and reads of `k'` and `h` keep all `k`
  cells fresh (`fresh_readK`, `fresh_readK'`, `fresh_readH`);
* at a fresh cell the outcome `none` has no weight (`qpost_none_zero`);
* **conditional expectations are preserved by fresh reads** (`diag_qpost`): for every diagonal
  event `Bad` that the read does not move, the outcome `(some v, m)` carries exactly `|V|⁻¹` of the
  mass of `Bad` with memory `m`. Summed over memories (`sum_diag_qpost`) the read value is
  independent of `Bad` and uniform.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live
open scoped Kronecker ENNReal ComplexOrder

section join

variable {B : QReg} {D : Type} [Fintype D] [DecidableEq D]

/-- The relabelling back to the held register after a read port. -/
noncomputable def joinOp (B : QReg) : LocalSig.instruments.{0}.Op (QReg.of (Unit × B)) :=
  ⟨Unit, fun _ ↦ B, SubInstrument.relabel (Equiv.uniqueProd B Unit)⟩

/-- The post-state of the relabelling back. -/
noncomputable def join (τ : SubState ((Unit × B) × D)) : SubState (B × D) :=
  ((LocalSig.Interp.instruments (joinOp B)).frame D).post τ ()


/-- The relabelling as an equivalence of the joint registers. -/
def joinEquiv (B : QReg) (D : Type) : (Unit × B) × D ≃ B × D :=
  (Equiv.uniqueProd B Unit).prodCongr (Equiv.refl D)

theorem join_eq (τ : SubState ((Unit × B) × D)) :
    (join τ).matrix = τ.matrix.submatrix (joinEquiv B D).symm (joinEquiv B D).symm := by
  ext a a'
  change (((SubInstrument.relabel (Equiv.uniqueProd B Unit)).branch ()).amplify D τ.matrix) a a' = _
  rw [MatrixMap.amplify_apply, SubInstrument.relabel_branch_apply]
  rfl

theorem diag_join (Q : Set (B × D)) (τ : SubState ((Unit × B) × D)) :
    diagMass Q (join τ).matrix = diagMass (joinEquiv B D ⁻¹' Q) τ.matrix := by
  rw [join_eq, diagMass, diagMass, ← Equiv.sum_comp (joinEquiv B D)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : joinEquiv B D a ∈ Q <;> simp [h]

theorem diag_join_snd (Q : Set D) (τ : SubState ((Unit × B) × D)) :
    diagMass {a | a.2 ∈ Q} (join τ).matrix = diagMass {a | a.2 ∈ Q} τ.matrix :=
  diag_join _ τ

theorem wt_join (τ : SubState ((Unit × B) × D)) : wt (join τ) = wt τ := by
  rw [wt, wt, join_eq]
  congr 2
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp (joinEquiv B D)]
  simp

theorem supp_join {Q : Set D} {τ : SubState ((Unit × B) × D)}
    (h : QuerySupportedOn Prod.snd Q τ.matrix) : QuerySupportedOn Prod.snd Q (join τ).matrix := by
  intro a a' ha
  rw [join_eq, Matrix.submatrix_apply] at ha
  exact h _ _ ha

theorem payoff_join {F : SubState (B × D) → ℝ≥0∞} (hF : Payoff F) :
    Payoff (fun τ : SubState ((Unit × B) × D) ↦ F (join τ)) :=
  letI : ∀ i, Fintype ((LocalSig.instruments.next (joinOp B) i).carrier × D) :=
    fun _ ↦ inferInstanceAs (Fintype (B × D))
  ⟨Weight.branch ((LocalSig.Interp.instruments (joinOp B)).frame D) () hF.weight,
    fun τ ↦ (hF.le _).trans (wt_join τ).le⟩

end join

section retain

variable {A : Type} [Fintype A] [DecidableEq A]

theorem retain_apply (G : Set A) (ρ : SubState A) (a b : A) :
    (retain G ρ).matrix a b = G.indicator 1 a * ρ.matrix a b * G.indicator 1 b := by
  change (setProj G * ρ.matrix * (setProj G)ᴴ) a b = _
  rw [conjTranspose_setProj, setProj, mul_diagonal, diagonal_mul]

theorem diag_retain (Q G : Set A) (ρ : SubState A) :
    diagMass Q (retain G ρ).matrix = diagMass (Q ∩ G) ρ.matrix := by
  unfold diagMass
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have e := retain_apply G ρ a a
  by_cases hq : a ∈ Q <;> by_cases hg : a ∈ G <;> simp [hq, hg, e]

theorem retain_univ (ρ : SubState A) : retain Set.univ ρ = ρ :=
  SubState.ext (by ext a b; rw [retain_apply]; simp)

theorem supp_retain_self {Λ : Type} (g : A → Λ) (C : Set Λ) (ρ : SubState A) :
    QuerySupportedOn g C (retain {a | g a ∈ C} ρ).matrix := by
  intro a b h
  rw [retain_apply] at h
  by_cases ha : g a ∈ C
  · by_cases hb : g b ∈ C
    · exact ⟨ha, hb⟩
    · rw [Set.indicator_of_notMem (show b ∉ {a | g a ∈ C} from hb), mul_zero] at h
      exact absurd rfl h
  · rw [Set.indicator_of_notMem (show a ∉ {a | g a ∈ C} from ha), zero_mul, zero_mul] at h
    exact absurd rfl h

end retain

section diag

variable {A W : Type} [Fintype A] [Fintype W] [DecidableEq W]

theorem sum_diag_mem (P : Set A) (mem : A → W) (ρ : Matrix A A ℂ) :
    ∑ w, diagMass {a | a ∈ P ∧ mem a = w} ρ = diagMass P ρ := by
  unfold diagMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (mem a)]
  · by_cases h : a ∈ P <;> simp [h]
  · intro w _ hw
    exact Set.indicator_of_notMem (fun h : a ∈ {a | a ∈ P ∧ mem a = w} ↦ hw h.2.symm) _
  · simp

theorem diag_inter_of_supp {Λ : Type} (g : A → Λ) (C : Set Λ) (P : Set A) {ρ : Matrix A A ℂ}
    (h : QuerySupportedOn g C ρ) : diagMass (P ∩ {a | g a ∈ C}) ρ = diagMass P ρ := by
  unfold diagMass
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : a ∈ P
  · by_cases hc : g a ∈ C
    · simp [hp, hc]
    · have h0 : ρ a a = 0 := by_contra fun hn ↦ hc (h a a hn).1
      simp [hp, hc, h0]
  · simp [hp]

end diag

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]
  [Nonempty X] [Nonempty Z] (m₀ : Finset S × M) {B : QReg}

/-- The port of a read. -/
abbrev rport (c : HwRead X Z (Finset S × M)) : (recHwSpec X Z S M).Port := .inl (.inl (.inr c))

/-- The held register as the trivial port register beside itself. -/
def rsplit (c : HwRead X Z (Finset S × M)) (B : QReg) :
    B ≃ (recHwSpec X Z S M).In (rport c) × B := (Equiv.uniqueProd B Unit).symm

/-- The post-state of one read port beside the held register. -/
noncomputable def qpost (c : HwRead X Z (Finset S × M)) (σ : SubState (B × State X Z S M))
    (r : c.Result) : SubState ((Unit × B) × State X Z S M) :=
  ((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) B (rsplit c B)).post σ r

theorem qpost_matrix (c : HwRead X Z (Finset S × M)) (σ : SubState (B × State X Z S M))
    (r : c.Result) :
    (qpost m₀ c σ r).matrix =
      (SubInstrument.relabel (queryEquivOut Unit (State X Z S M) B)).branch ()
        ((MatrixMap.conj (hwReadKraus c r)).amplify B
          ((SubInstrument.relabel (queryEquivIn (rsplit c B) (State X Z S M))).branch ()
            σ.matrix)) := by
  refine (queryStep_branch_apply (R := runtimeR (X := X) (Z := Z) m₀) (rport c) B (rsplit c B) r
    σ.matrix).trans ?_
  erw [DSubInstrument.branch_frame_apply, spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r]
  rfl

/-- The support of the database moves along the Kraus operators of the read. -/
theorem supp_qpost (c : HwRead X Z (Finset S × M)) (r : c.Result) {Q Q' : Set (State X Z S M)}
    (hK : ∀ t s, hwReadKraus c r ((), t) ((), s) ≠ 0 → s ∈ Q → t ∈ Q')
    {σ : SubState (B × State X Z S M)} (hσ : QuerySupportedOn Prod.snd Q σ.matrix) :
    QuerySupportedOn Prod.snd Q' (qpost m₀ c σ r).matrix := by
  rw [qpost_matrix]
  have h₁ := (hσ.branch_relabel (queryEquivIn (rsplit c B) (State X Z S M))).imp
    (q' := fun a : (Unit × State X Z S M) × B ↦ a.1.2) (S' := Q) fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (queryEquivIn (rsplit c B) (State X Z S M)).surjective a
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  have h₂ := QuerySupportedOn.amplify_fst (q := fun a : Unit × State X Z S M ↦ a.2)
    (q' := fun a : Unit × State X Z S M ↦ a.2) (Φ := MatrixMap.conj (hwReadKraus c r))
    (fun σ' hσ' ↦ hσ'.conj fun ⟨u', t⟩ ⟨u, s⟩ hk hs ↦ by
      cases u; cases u'; exact hK t s hk hs) h₁
  refine (h₂.branch_relabel (queryEquivOut Unit (State X Z S M) B)).imp fun a ha ↦ ?_
  obtain ⟨_, rfl⟩ := (queryEquivOut Unit (State X Z S M) B).surjective a
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha

/-! ## The Kraus operators of the three reads -/

section kraus

variable {t s : State X Z S M}

theorem kraus_hw {c : HwRead X Z (Finset S × M)} {r : c.Result}
    (h : hwReadKraus c r ((), t) ((), s) ≠ 0) : t.2.1 = s.2.1 := by
  cases c <;> simp only [hwReadKraus, readKrausH, readKrausK, readKrausK'] at h <;>
    have := congrArg Prod.fst (clsKraus_ne_zero_cls (one_kronecker_ne_zero h).2).2 <;>
    exact this

theorem kraus_readK {x : X} {u : (Finset S × M) → Option Z → Finset S × M} {r : Option Z × _}
    (h : hwReadKraus (.readK x u) r ((), t) ((), s) ≠ 0) :
    t.1.1 = s.1.1 ∧ t.1.2.2 = s.1.2.2 ∧ ∀ x' ≠ x, t.1.2.1 x' = s.1.2.1 x' := by
  simp only [hwReadKraus, readKrausK] at h
  have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
  obtain ⟨h₁, h₂⟩ := one_kronecker_ne_zero h₀
  obtain ⟨h₃, h₄⟩ := kronecker_one_ne_zero h₂
  exact ⟨h₁, h₄, fun x' hx ↦ cellRead_apply_ne_zero h₃ x' hx⟩

theorem kraus_readK' {x : X} {u : (Finset S × M) → Option Z → Finset S × M} {r : Option Z × _}
    (h : hwReadKraus (.readK' x u) r ((), t) ((), s) ≠ 0) :
    t.1.1 = s.1.1 ∧ t.1.2.1 = s.1.2.1 := by
  simp only [hwReadKraus, readKrausK'] at h
  have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
  obtain ⟨h₁, h₂⟩ := one_kronecker_ne_zero h₀
  obtain ⟨h₃, -⟩ := one_kronecker_ne_zero h₂
  exact ⟨h₁, h₃⟩

theorem kraus_readH {z : Z} {u : (Finset S × M) → Option X → Finset S × M} {r : Option X × _}
    (h : hwReadKraus (.readH z u) r ((), t) ((), s) ≠ 0) : t.1.2 = s.1.2 := by
  simp only [hwReadKraus, readKrausH] at h
  have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
  exact (kronecker_one_ne_zero h₀).2

theorem fresh_readK {x x' : X} (hx : x' ≠ x) {u : (Finset S × M) → Option Z → Finset S × M}
    {r : Option Z × _} (h : hwReadKraus (.readK x u) r ((), t) ((), s) ≠ 0)
    (hs : Fresh false x' s) : Fresh false x' t := by
  simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  rw [(kraus_readK h).2.2 x' hx, kraus_hw h]
  exact hs

theorem fresh_readK' {x x' : X} {u : (Finset S × M) → Option Z → Finset S × M}
    {r : Option Z × _} (h : hwReadKraus (.readK' x u) r ((), t) ((), s) ≠ 0)
    (hs : Fresh false x' s) : Fresh false x' t := by
  simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  rw [(kraus_readK' h).2, kraus_hw h]
  exact hs

theorem fresh_readH {z : Z} {x' : X} {u : (Finset S × M) → Option X → Finset S × M}
    {r : Option X × _} (h : hwReadKraus (.readH z u) r ((), t) ((), s) ≠ 0)
    (hs : Fresh false x' s) : Fresh false x' t := by
  simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  rw [show t.1.2.1 x' = s.1.2.1 x' from congrArg (fun d ↦ d.1 x') (kraus_readH h), kraus_hw h]
  exact hs

end kraus

/-! ## The outcome `none` at a fresh cell -/

theorem conj_eq_zero_of_mul {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {K : Matrix A A ℂ} {f : Set A} (hK : K * setProj f = 0) {ρ : Matrix (A × E) (A × E) ℂ}
    (h : QuerySupportedOn Prod.fst f ρ) : (MatrixMap.conj K).amplify E ρ = 0 := by
  rw [← fixes f h, Stopped.amplify_conj_conj, hK]
  simp

theorem qpost_none_zero (c : HwRead X Z (Finset S × M)) (r : c.Result) (P : Set (State X Z S M))
    (hK : hwReadKraus c r * setProj {a : Unit × State X Z S M | a.2 ∈ P} = 0)
    {σ : SubState (B × State X Z S M)} (hσ : QuerySupportedOn Prod.snd P σ.matrix) :
    (qpost m₀ c σ r).matrix = 0 := by
  rw [qpost_matrix]
  have h₁ := (hσ.branch_relabel (queryEquivIn (rsplit c B) (State X Z S M))).imp
    (q' := fun a : (Unit × State X Z S M) × B ↦ a.1) (S' := {a | a.2 ∈ P}) fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (queryEquivIn (rsplit c B) (State X Z S M)).surjective a
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  rw [conj_eq_zero_of_mul hK h₁]
  ext a b
  simp [SubInstrument.relabel_branch_apply]

theorem unit_mul_zero {A : Type} [Fintype A] [DecidableEq A] {K : Matrix A A ℂ} {f : Set A}
    (h : K * setProj f = 0) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ K) * setProj {a : Unit × A | a.2 ∈ f} = 0 := by
  rw [unit_proj, ← mul_kronecker_mul, h, Matrix.mul_one, kronecker_zero]

theorem freshProj_eq (z : Z) :
    Stopped.freshProj (X := X) (M := Finset S × M) z = setProj {s | Stopped.FreshH z s} := by
  ext a b
  simp only [Stopped.freshProj, setProj, diagonal_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply]

theorem freshMemProj_eq (z : Z) (m : Finset S × M) :
    Stopped.freshMemProj (X := X) z m = setProj {s | s ∈ {s | Stopped.FreshH z s} ∧ s.2.2 = m} := by
  ext a b
  simp only [Stopped.freshMemProj, setProj, diagonal_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply]

theorem none_readK {x : X} {u : (Finset S × M) → Option Z → Finset S × M} (m : Finset S × M)
    {σ : SubState (B × State X Z S M)} (hσ : QuerySupportedOn Prod.snd {s | Fresh false x s} σ.matrix) :
    (qpost m₀ (.readK x u) σ (none, m)).matrix = 0 :=
  qpost_none_zero m₀ _ _ _ (unit_mul_zero (by simpa [Live.step] using none_zero false x u m)) hσ

theorem none_readK' {x : X} {u : (Finset S × M) → Option Z → Finset S × M} (m : Finset S × M)
    {σ : SubState (B × State X Z S M)} (hσ : QuerySupportedOn Prod.snd {s | Fresh true x s} σ.matrix) :
    (qpost m₀ (.readK' x u) σ (none, m)).matrix = 0 :=
  qpost_none_zero m₀ _ _ _ (unit_mul_zero (by simpa [Live.step] using none_zero true x u m)) hσ

theorem none_readH {z : Z} {u : (Finset S × M) → Option X → Finset S × M} (m : Finset S × M)
    {σ : SubState (B × State X Z S M)}
    (hσ : QuerySupportedOn Prod.snd {s | Stopped.FreshH z s} σ.matrix) :
    (qpost m₀ (.readH z u) σ (none, m)).matrix = 0 :=
  qpost_none_zero m₀ _ _ _
    (unit_mul_zero (by rw [← freshProj_eq]; exact Stopped.readKrausH_none_mul_freshProj z u m)) hσ

/-! ## Fresh reads preserve conditional expectations -/

private theorem branch_mass (c : HwRead X Z (Finset S × M)) (r : c.Result)
    (bad : Set (State X Z S M)) (σ : SubState (B × State X Z S M)) :
    diagMass {a | a.2 ∈ bad} (qpost m₀ c σ r).matrix =
    diagMass {a : (Unit × State X Z S M) × B | a.1.2 ∈ bad}
      ((MatrixMap.conj (hwReadKraus c r)).amplify B
        ((SubInstrument.relabel (queryEquivIn (rsplit c B) (State X Z S M))).branch () σ.matrix)) := by
  rw [qpost_matrix]
  exact diag_relabel (queryEquivOut Unit (State X Z S M) B) {a | a.2 ∈ bad} _

/-- **Conditional expectation under a fresh read.** If on the fresh states `f` the outcome
`(some v, m)` is an exact uniform draw (`hG`) and the read never moves a basis state into or out of
`Bad` (`hb`), then after the outcome the mass of `Bad` is exactly `|V|⁻¹` times the mass of the
fresh states of `Bad` with memory `m`, whatever the entanglement with the held register. -/
theorem diag_qpost (c : HwRead X Z (Finset S × M)) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (res : V → (Finset S × M) → c.Result) (K : V → (Finset S × M) → Matrix (State X Z S M) (State X Z S M) ℂ)
    (hstep : ∀ v m, hwReadKraus c (res v m) = (1 : Matrix Unit Unit ℂ) ⊗ₖ K v m)
    (f : Set (State X Z S M))
    (hG : ∀ v m, (K v m * setProj f)ᴴ * (K v m * setProj f) =
      (Fintype.card V : ℂ)⁻¹ • setProj {s | s ∈ f ∧ s.2.2 = m})
    (Bad : Set (State X Z S M)) (hb : ∀ v m t s, K v m t s ≠ 0 → (t ∈ Bad ↔ s ∈ Bad))
    {σ : SubState (B × State X Z S M)} (hσ : QuerySupportedOn Prod.snd f σ.matrix) (v : V)
    (m : Finset S × M) :
    diagMass {a | a.2 ∈ Bad} (qpost m₀ c σ (res v m)).matrix =
      (Fintype.card V : ℝ≥0∞)⁻¹ * diagMass {a | a.2 ∈ f ∧ a.2.2.2 = m ∧ a.2 ∈ Bad} σ.matrix := by
  let d := queryEquivIn (rsplit c B) (State X Z S M)
  let σ' := (SubInstrument.relabel d).branch () σ.matrix
  have hpos : σ'.PosSemidef := (SubInstrument.relabel d).posSemidef_branch_apply () σ.posSemidef
  have hs : QuerySupportedOn Prod.fst {a : Unit × State X Z S M | a.2 ∈ f} σ' := by
    refine (hσ.branch_relabel d).imp fun a ha ↦ ?_
    obtain ⟨w, rfl⟩ := d.surjective a
    rw [Function.comp_apply, Equiv.symm_apply_apply] at ha
    exact ha
  have h := diagMass_bad_amplify (T := fun v m ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ K v m)
    (mem := fun a : Unit × State X Z S M ↦ a.2.2.2)
    (bad := fun _ ↦ {a : Unit × State X Z S M | a.2 ∈ Bad}) hpos (fixes _ hs) v m
    (unit_gram _ _ _ _ (hG v m))
    (fun a' a hk ↦ hb v m a'.2 a.2 (one_kronecker_ne_zero hk).2)
  rw [branch_mass, hstep]
  refine h.trans ?_
  congr 1
  have he := diag_relabel d.symm {a : B × State X Z S M | a.2 ∈ f ∧ a.2.2.2 = m ∧ a.2 ∈ Bad} σ'
  have hσ' : (SubInstrument.relabel d.symm).branch () σ' = σ.matrix := by
    ext a b
    simp only [σ', SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [hσ'] at he
  rw [he]
  rfl

theorem diag_qpost_le (c : HwRead X Z (Finset S × M)) (r : c.Result) (Bad : Set (State X Z S M))
    (σ : SubState (B × State X Z S M)) :
    diagMass {a | a.2 ∈ Bad} (qpost m₀ c σ r).matrix ≤ wt (qpost m₀ c σ r) := by
  exact diagMass_le _ (qpost m₀ c σ r).posSemidef

end leanSphincs.QuantumGame.Qrpm.Trial
