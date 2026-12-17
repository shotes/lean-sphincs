module

public import Proof.Qrpm.Assembly.RepeatRead

@[expose] public section

/-!
# Post-states of reads of decompressed-fixed cells

For a read port of the record runtime beside a held register (`qpost`):

* `dsupp_readH`, `dsupp_readK`, `dsupp_readK'`: every property of the decompressed databases and
  hardwired cells survives, and the content of the read cell is the outcome;
* `qpost_classical`: on a substate whose decompressed support lies in `E`, a read whose Kraus
  operator agrees on `E` with `Mk` acts as `Mk`;
* `diag_qpost_mem`: when `Mk` is the classical memory update `memKraus m m'`, the outcome carries
  exactly the mass, before the read, of every memory-blind event with memory `m`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree dsupp_zero
  eq_zero_of_dsupp_empty dsupp_frame qso_dec_queryStep ecut_eq_iff decRead_ne_zero)
open scoped Kronecker ENNReal ComplexOrder

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]
  [Nonempty X] [Nonempty Z] (m₀ : Finset S × M) {B : QReg}

local notation "St" => State X Z S M

/-! ## Decompressed entries of the reads of `k`, `k'` -/

theorem decReadK_ne_zero {x : X} {upd : (Finset S × M) → Option Z → Finset S × M}
    {r : Option Z × (Finset S × M)} {a' a : Unit × St}
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M)) * hwReadKraus (.readK x upd) r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M))) a' a ≠ 0) :
    a'.2.1 = a.2.1 ∧ a'.2.2.1 = a.2.2.1 ∧ cK x a.2 = r.1 := by
  change (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M)) *
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x upd r) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M))) a' a ≠ 0 at h
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] at h
  obtain ⟨-, h'⟩ := one_kronecker_ne_zero h
  rw [compressReg, readKrausK, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec,
    clsKraus_apply] at h'
  split_ifs at h' with hc
  · obtain ⟨hD, hhit⟩ := compressDbs_readK_ne_zero h'
    exact ⟨hD, by rw [hc.2], hhit⟩
  · exact absurd rfl h'

theorem decReadK'_ne_zero {x : X} {upd : (Finset S × M) → Option Z → Finset S × M}
    {r : Option Z × (Finset S × M)} {a' a : Unit × St}
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M)) * hwReadKraus (.readK' x upd) r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M))) a' a ≠ 0) :
    a'.2.1 = a.2.1 ∧ a'.2.2.1 = a.2.2.1 ∧ cK' x a.2 = r.1 := by
  change (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M)) *
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x upd r) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M))) a' a ≠ 0 at h
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] at h
  obtain ⟨-, h'⟩ := one_kronecker_ne_zero h
  rw [compressReg, readKrausK', kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec,
    clsKraus_apply] at h'
  split_ifs at h' with hc
  · obtain ⟨hD, hhit⟩ := compressDbs_readK'_ne_zero h'
    exact ⟨hD, by rw [hc.2], hhit⟩
  · exact absurd rfl h'

/-! ## Decompressed support after a read -/

theorem dsupp_readH {G : Set St} (hG : DbFree G) (z : Z)
    (u : (Finset S × M) → Option X → Finset S × M) (r : Option X × (Finset S × M))
    {σ : SubState (B × St)} (hσ : DSupp G σ.matrix) :
    DSupp (G ∩ {s | cH z s = r.1}) (qpost m₀ (.readH z u) σ r).matrix := by
  have h := qso_dec_queryStep (runtimeR (X := X) (Z := Z) m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self (rport (.readH z u)) r (hwReadKraus (.readH z u) r)
    (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z u) r)
    (T' := G ∩ {s | cH z s = r.1})
    (fun a' a hK ha ↦ by
      obtain ⟨h1, h2, h3⟩ := decRead_ne_zero hK
      refine ⟨hG _ _ ha h1 h2, ?_⟩
      change (a'.2.2.1.1 z).or (a'.2.1.1 z) = r.1
      rw [h1, h2]
      exact h3) B (rsplit (.readH z u) B) (ρ := σ.matrix) hσ
  exact h

theorem dsupp_readK {G : Set St} (hG : DbFree G) (x : X)
    (u : (Finset S × M) → Option Z → Finset S × M) (r : Option Z × (Finset S × M))
    {σ : SubState (B × St)} (hσ : DSupp G σ.matrix) :
    DSupp (G ∩ {s | cK x s = r.1}) (qpost m₀ (.readK x u) σ r).matrix := by
  have h := qso_dec_queryStep (runtimeR (X := X) (Z := Z) m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self (rport (.readK x u)) r (hwReadKraus (.readK x u) r)
    (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readK x u) r)
    (T' := G ∩ {s | cK x s = r.1})
    (fun a' a hK ha ↦ by
      obtain ⟨h1, h2, h3⟩ := decReadK_ne_zero hK
      refine ⟨hG _ _ ha h1 h2, ?_⟩
      change (a'.2.2.1.2.1 x).or (a'.2.1.2.1 x) = r.1
      rw [h1, h2]
      exact h3) B (rsplit (.readK x u) B) (ρ := σ.matrix) hσ
  exact h

theorem dsupp_readK' {G : Set St} (hG : DbFree G) (x : X)
    (u : (Finset S × M) → Option Z → Finset S × M) (r : Option Z × (Finset S × M))
    {σ : SubState (B × St)} (hσ : DSupp G σ.matrix) :
    DSupp (G ∩ {s | cK' x s = r.1}) (qpost m₀ (.readK' x u) σ r).matrix := by
  have h := qso_dec_queryStep (runtimeR (X := X) (Z := Z) m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self (rport (.readK' x u)) r (hwReadKraus (.readK' x u) r)
    (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readK' x u) r)
    (T' := G ∩ {s | cK' x s = r.1})
    (fun a' a hK ha ↦ by
      obtain ⟨h1, h2, h3⟩ := decReadK'_ne_zero hK
      refine ⟨hG _ _ ha h1 h2, ?_⟩
      change (a'.2.2.1.2.2 x).or (a'.2.1.2.2 x) = r.1
      rw [h1, h2]
      exact h3) B (rsplit (.readK' x u) B) (ρ := σ.matrix) hσ
  exact h

/-- The relabelling back keeps the decompressed support. -/
theorem dsupp_join {G : Set St} {τ : SubState ((Unit × B) × St)} (h : DSupp G τ.matrix) :
    DSupp G (join τ).matrix :=
  dsupp_frame (SubInstrument.relabel (Equiv.uniqueProd B Unit)) () h

/-- A zero post-state when the decompressed support is empty. -/
theorem matrix_eq_zero_of_dsupp {D : Type} [Fintype D] [DecidableEq D] {ρ : Matrix (D × St) (D × St) ℂ}
    {G : Set St} (h : DSupp G ρ) (hG : G = ∅) : ρ = 0 := by
  subst hG
  exact eq_zero_of_dsupp_empty h

/-! ## The read as a classical update -/

theorem conj_fixed_of_dsupp (E : Set St) [DecidablePred (· ∈ E)] {σ : SubState (B × St)}
    (hσ : DSupp E σ.matrix) :
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) σ.matrix = σ.matrix := by
  have h := congrArg SubState.matrix ((ecut_eq_iff E σ).mpr hσ)
  rwa [Sector.ecut_matrix] at h

/-- **On a substate decompressed-supported in `E`, a read acts as any operator agreeing with its
Kraus operator on `E`.** -/
theorem qpost_classical (c : HwRead X Z (Finset S × M)) (r : c.Result) (E : Set St)
    [DecidablePred (· ∈ E)] (Mk : Matrix (Unit × St) (Unit × St) ℂ)
    (hK : hwReadKraus c r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E) =
      Mk * ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E))
    {σ : SubState (B × St)} (hσ : DSupp E σ.matrix) :
    (qpost m₀ c σ r).matrix =
      (SubInstrument.relabel (queryEquivOut Unit St B)).branch ()
        ((MatrixMap.conj Mk).amplify B
          ((SubInstrument.relabel (queryEquivIn (rsplit c B) St)).branch () σ.matrix)) := by
  rw [qpost_matrix]
  congr 1
  have h1 := conj_fixed_of_dsupp E hσ
  have h2 := LinearMap.congr_fun (intertwines_relabel_queryEquivIn (MatrixMap.conj (hwDecProj E))
    (rsplit c B) ()) σ.matrix
  simp only [LinearMap.comp_apply] at h2
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, h1] at h2
  have k1 := Stopped.amplify_conj_conj (E := B.carrier) (hwReadKraus c r)
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E)
    ((SubInstrument.relabel (queryEquivIn (rsplit c B) St)).branch () σ.matrix)
  have k2 := Stopped.amplify_conj_conj (E := B.carrier) Mk
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E)
    ((SubInstrument.relabel (queryEquivIn (rsplit c B) St)).branch () σ.matrix)
  refine (congrArg ((MatrixMap.conj (hwReadKraus c r)).amplify B.carrier) h2).trans ?_
  refine k1.trans (Eq.trans ?_
    ((congrArg ((MatrixMap.conj Mk).amplify B.carrier) h2).trans k2).symm)
  rw [hK]

theorem setProj_univ' {α : Type} [Fintype α] [DecidableEq α] : setProj (Set.univ : Set α) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [setProj]
  · simp [setProj, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem gram_memKraus (m m' : Finset S × M) :
    (memKraus (X := X) (Z := Z) m m')ᴴ * memKraus m m' =
      setProj {a : Unit × St | a.2.2.2 = m} := by
  rw [memKraus, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_clsKraus_mul_self (fun b : Hw X Z × (Finset S × M) ↦ b.2 = m)
      (fun b ↦ (b.1, m')) (fun _ ↦ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ))
      (fun b b' hb hb' he ↦ Prod.ext (Prod.ext_iff.mp he).1 (hb.trans hb'.symm))]
  ext ⟨u, D, b⟩ ⟨u', D', b'⟩
  rw [kroneckerMap_apply, blockDiagonal_apply, setProj, diagonal_apply]
  have hu : u = u' := Subsingleton.elim _ _
  subst hu
  by_cases hb : b = b'
  · subst hb
    by_cases hD : D = D'
    · subst hD
      by_cases hm : b.2 = m <;> simp [hm]
    · have : ((u, D, b) : Unit × St) ≠ (u, D', b) := fun h ↦ hD (congrArg (fun a ↦ a.2.1) h)
      by_cases hm : b.2 = m <;> simp [hm, this, Matrix.one_apply_ne hD]
  · have : ((u, D, b) : Unit × St) ≠ (u, D', b') := fun h ↦ hb (congrArg (fun a ↦ a.2.2) h)
    simp [hb, this]

theorem memKraus_blind {Bad : Set St} (hB : MemBlind Bad) (m m' : Finset S × M) :
    ∀ a' a : Unit × St, memKraus (X := X) (Z := Z) m m' a' a ≠ 0 → (a'.2 ∈ Bad ↔ a.2 ∈ Bad) := by
  rintro ⟨u', s'⟩ ⟨u, s⟩ h
  obtain ⟨-, h'⟩ := one_kronecker_ne_zero h
  rw [clsKraus_apply] at h'
  split_ifs at h' with hc
  · have h1 : s'.1 = s.1 := by
      by_contra hne
      exact h' (Matrix.one_apply_ne hne)
    exact hB s' s h1 (by rw [hc.2])
  · exact absurd rfl h'

/-- **Exact mass of a memory-blind event after the outcome of a classical update.** -/
theorem diag_qpost_mem (c : HwRead X Z (Finset S × M)) (r : c.Result) (E : Set St)
    [DecidablePred (· ∈ E)] (m m' : Finset S × M)
    (hK : hwReadKraus c r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E) =
      memKraus m m' * ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj E))
    {Bad : Set St} (hB : MemBlind Bad) {σ : SubState (B × St)} (hσ : DSupp E σ.matrix) :
    diagMass {a | a.2 ∈ Bad} (qpost m₀ c σ r).matrix =
      diagMass {a : B × St | a.2.2.2 = m ∧ a.2 ∈ Bad} σ.matrix := by
  set σ' := (SubInstrument.relabel (queryEquivIn (rsplit c B) St)).branch () σ.matrix
  have hpos : σ'.PosSemidef :=
    (SubInstrument.relabel (queryEquivIn (rsplit c B) St)).posSemidef_branch_apply () σ.posSemidef
  have hG : (memKraus (X := X) (Z := Z) m m' * setProj Set.univ)ᴴ *
      (memKraus m m' * setProj Set.univ) =
        (Fintype.card Unit : ℂ)⁻¹ • setProj {a : Unit × St | a ∈ Set.univ ∧ a.2.2.2 = m} := by
    rw [setProj_univ', Matrix.mul_one, gram_memKraus, Fintype.card_unit, Nat.cast_one, inv_one,
      one_smul]
    congr 1
    ext a
    simp
  have h := diagMass_bad_amplify (A := Unit × St) (E := B) (Z := Unit) (M := Finset S × M)
    (T := fun _ _ ↦ memKraus m m') (f := Set.univ) (mem := fun a ↦ a.2.2.2)
    (bad := fun _ ↦ {a | a.2 ∈ Bad}) hpos (fixes _ (querySupportedOn_univ _ _)) () m hG
    (memKraus_blind hB m m')
  rw [qpost_classical m₀ c r E _ hK hσ, diag_relabel]
  have e1 : (queryEquivOut Unit St B) ⁻¹' {a : (Unit × B) × St | a.2 ∈ Bad} =
      {a : (Unit × St) × B | a.1 ∈ {a : Unit × St | a.2 ∈ Bad}} := by
    ext ⟨⟨o, d⟩, e⟩
    rfl
  rw [e1, h, Fintype.card_unit, Nat.cast_one, inv_one, one_mul]
  refine (diag_relabel (queryEquivIn (rsplit c B) St)
    {a : (Unit × St) × B.carrier | a.1 ∈ Set.univ ∧ a.1.2.2.2 = m ∧ a.1 ∈ {a | a.2 ∈ Bad}}
    σ.matrix).trans ?_
  congr 1
  ext ⟨b, s⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  rfl

theorem sum_diag_mem_bad (Bad : Set St) (σ : Matrix (B × St) (B × St) ℂ) :
    ∑ m : Finset S × M, diagMass {a : B × St | a.2.2.2 = m ∧ a.2 ∈ Bad} σ =
      diagMass {a | a.2 ∈ Bad} σ := by
  rw [← sum_diag_mem {a : B × St | a.2 ∈ Bad} (fun a ↦ a.2.2.2) σ]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (diagMass · σ) ?_
  ext a
  simp [and_comm]

end leanSphincs.QuantumGame.Qrpm.Trial
