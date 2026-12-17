module

public import Proof.Qrom.Assembly.TrialRequest

@[expose] public section

/-!
# Scanned substates: untouched cells, decompressed contents, repeated scans

For the scanned substates `scanned ρ tr` of a request of the QROM cut:

* **(a) compressed basis** (`supp_scan`, `supp_scanned`, `supp_scanned_retain`): any support
  property of the input that looks only at the hardwired cells, the databases of `k`, `k'` and the
  cells of `h` outside those read in `tr` (`Local`) holds after the disclosure and the scan; in
  particular on `Cut.retain G ρ` for any such `G` chosen per transcript.
* **(b) decompressed basis** (`dsupp_scan`, `dsupp_scanned`, `dsupp_scanned_value`): every
  property of the decompressed databases and the hardwired cells (`DbFree`) persists, and every
  cell read in `tr` reports the value of `tr`; under no decompressed `⊥` it holds that value.
* **(c) repeated scans** (`scan_fixed`, `scanned_fixed`, `wt_scanned_fixed`): from a substate
  whose decompressed window already reports a stopped transcript `tr`, every other transcript has
  zero branch and `tr` keeps the whole weight.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete Coordinates _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Support of the classical register -/

section support

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}

/-- The operator is supported on register states in `G`. -/
def Supp (G : Set (HwReg X Z M)) (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : Prop :=
  QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2) G ρ

/-- Every branch of `d` keeps the support in `G`. -/
def KeepsS (G : Set (HwReg X Z M)) (d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α) :
    Prop :=
  ∀ a σ, Supp G σ → Supp G (d.branch a σ)

theorem supp_zero (G : Set (HwReg X Z M)) :
    Supp G (0 : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) :=
  querySupportedOn_zero _ _

theorem Supp.tsum {ι : Type} {G : Set (HwReg X Z M)}
    {f : ι → Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ} (h : ∀ i, Supp G (f i)) :
    Supp G (∑' i, f i) :=
  QuerySupportedOn.tsum h

theorem KeepsS.bind {G : Set (HwReg X Z M)} {d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α}
    {k : α → SubInstrument (B × HwReg X Z M) (C × HwReg X Z M) β} (hd : KeepsS G d)
    (hk : ∀ a, KeepsS G (k a)) : KeepsS G (d.bind k) := fun c σ hσ ↦ by
  erw [DSubInstrument.branch_bind_apply]
  exact Supp.tsum fun a ↦ hk a c _ (hd a σ hσ)

theorem keepsS_pure (G : Set (HwReg X Z M)) (a : α) :
    KeepsS G (SubInstrument.pure a : SubInstrument (A × HwReg X Z M) (A × HwReg X Z M) α) :=
  fun a' σ hσ ↦ by
    by_cases h : a' = a
    · subst h
      erw [SubInstrument.branch_pure_self]
      exact hσ
    · rw [SubInstrument.branch_pure_of_ne h, LinearMap.zero_apply]
      exact supp_zero G

theorem keepsS_frame (G : Set (HwReg X Z M)) (p : SubInstrument A B α) :
    KeepsS G (p.frame (HwReg X Z M)) := fun a σ hσ ↦ by
  erw [DSubInstrument.branch_frame_apply]
  exact QuerySupportedOn.amplify_snd (q := fun s : HwReg X Z M ↦ s) hσ _

/-- A diagonal retain onto the register states in `G` is supported in `G` (for any instances). -/
theorem supp_retain {fT : Fintype (B × HwReg X Z M)} {dT : DecidableEq (B × HwReg X Z M)}
    (G : Set (HwReg X Z M)) (ρ : @SubState (B × HwReg X Z M) fT) :
    Supp G (@Cut.retain _ fT dT {a | a.2 ∈ G} ρ).matrix := by
  intro i j h
  change (MatrixMap.conj (setProj {a : B × HwReg X Z M | a.2 ∈ G}) ρ.matrix) i j ≠ 0 at h
  rw [MatrixMap.conj_apply, setProj, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  refine ⟨?_, ?_⟩
  · by_contra hi
    exact h (by simp [Set.indicator_of_notMem (show i ∉ {a : B × HwReg X Z M | a.2 ∈ G} from hi)])
  · by_contra hj
    exact h (by simp [Set.indicator_of_notMem (show j ∉ {a : B × HwReg X Z M | a.2 ∈ G} from hj)])

/-- `G` sees only the hardwired cells, the databases of `k` and `k'`, and the cells of `h`
outside `C`; never the memory (record labels and signer memory). -/
def Local (C : Set Z) (G : Set (HwReg X Z M)) : Prop :=
  ∀ s s', s ∈ G → s'.2.1 = s.2.1 → s'.1.2 = s.1.2 → (∀ z ∉ C, s'.1.1 z = s.1.1 z) → s' ∈ G

theorem Local.compl {C : Set Z} {G : Set (HwReg X Z M)} (h : Local C G) : Local C Gᶜ :=
  fun s s' hs hW hk hh hs' ↦ hs (h s' s hs' hW.symm hk.symm fun z hz ↦ (hh z hz).symm)

theorem Local.inter {C : Set Z} {G G' : Set (HwReg X Z M)} (h : Local C G) (h' : Local C G') :
    Local C (G ∩ G') :=
  fun s s' hs hW hk hh ↦ ⟨h s s' hs.1 hW hk hh, h' s s' hs.2 hW hk hh⟩

/-- A read of `h` at `z` changes only cell `z` of `h` and the memory. -/
theorem readKrausH_ne_zero {z : Z} {upd : M → Option X → M} {r : Option X × M}
    {s' s : HwReg X Z M} (hK : readKrausH z upd r s' s ≠ 0) :
    s'.2.1 = s.2.1 ∧ s'.1.2 = s.1.2 ∧ ∀ x ≠ z, s'.1.1 x = s.1.1 x := by
  simp only [readKrausH, clsKraus_apply] at hK
  split_ifs at hK with hc
  · rw [kroneckerMap_apply] at hK
    refine ⟨by rw [hc.2], ?_, fun x hx ↦ cellRead_apply_ne_zero (left_ne_zero_of_mul hK) x hx⟩
    by_contra hne
    exact hK (by rw [Matrix.one_apply_ne hne, mul_zero])
  · exact absurd rfl hK

theorem supp_conj_readH {C : Set Z} {G : Set (HwReg X Z M)} (hG : Local C G) {z : Z}
    (hz : z ∈ C) (upd : M → Option X → M) (r : Option X × M)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (h : Supp G σ) :
    Supp G (MatrixMap.conj (hwReadKraus (.readH z upd) r) σ) :=
  QuerySupportedOn.conj h fun m' m hK hm ↦ by
    rw [hwReadKraus_readH, kroneckerMap_apply] at hK
    obtain ⟨h1, h2, h3⟩ := readKrausH_ne_zero (right_ne_zero_of_mul hK)
    exact hG _ _ hm h1 h2 fun x hx ↦ h3 x fun e ↦ hx (e ▸ hz)

end support

/-! ## The decompressed register -/

section dec

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype M] [DecidableEq M] {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype C] [DecidableEq C] {α β : Type}

/-- The decompression of every database cell, beside a workspace. -/
noncomputable def dec (B : Type) [Fintype B] [DecidableEq B] :
    MatrixMap (B × HwReg X Z M) (B × HwReg X Z M) :=
  (MatrixMap.conj (compressReg X Z M)).amplifyLeft B

/-- The decompressed operator is supported on register states in `G`. -/
def DSupp (G : Set (HwReg X Z M)) (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : Prop :=
  Supp G (dec B ρ)

/-- The decompressed content of cell `z` of `h`: its hardwired value, else its database value. -/
def content (z : Z) (s : HwReg X Z M) : Option X := (s.2.1.1 z).or (s.1.1 z)

/-- `G` looks only at the databases and the hardwired cells, not at the memory. -/
def DbFree (G : Set (HwReg X Z M)) : Prop :=
  ∀ s s', s ∈ G → s'.1 = s.1 → s'.2.1 = s.2.1 → s' ∈ G

theorem DbFree.inter {G G' : Set (HwReg X Z M)} (h : DbFree G) (h' : DbFree G') :
    DbFree (G ∩ G') :=
  fun s s' hs h1 h2 ↦ ⟨h s s' hs.1 h1 h2, h' s s' hs.2 h1 h2⟩

theorem dec_dec (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : dec B (dec B ρ) = ρ := by
  unfold dec
  rw [MatrixMap.amplifyLeft_conj, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one,
    MatrixMap.conj_one]
  rfl

theorem DSupp.mono {G G' : Set (HwReg X Z M)} (h : G ⊆ G')
    {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ} (hρ : DSupp G ρ) : DSupp G' ρ :=
  QuerySupportedOn.mono hρ h

theorem dsupp_zero (G : Set (HwReg X Z M)) :
    DSupp G (0 : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) := by
  unfold DSupp
  rw [map_zero]
  exact supp_zero G

/-- Decompressed support in no state is the zero operator. -/
theorem eq_zero_of_dsupp_empty {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (h : DSupp (∅ : Set (HwReg X Z M)) ρ) : ρ = 0 := by
  have h0 : dec B ρ = 0 := by
    ext i j
    by_contra hne
    exact (h i j hne).1
  rw [← dec_dec ρ, h0, map_zero]

theorem DSupp.tsum {ι : Type} {G : Set (HwReg X Z M)}
    {f : ι → Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ} (h : ∀ i, DSupp G (f i)) :
    DSupp G (∑' i, f i) := by
  by_cases hs : Summable f
  · unfold DSupp
    have hc : Continuous (dec (X := X) (Z := Z) (M := M) B) := by
      have he : ⇑(dec (X := X) (Z := Z) (M := M) B) = fun ρ ↦
          ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M) * ρ *
            ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M)ᴴ := by
        funext ρ
        rw [dec, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply]
      rw [he]
      exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    rw [hs.map_tsum (dec B) hc]
    exact Supp.tsum h
  · rw [tsum_eq_zero_of_not_summable hs]
    exact dsupp_zero G

theorem dsupp_bind {G : Set (HwReg X Z M)} (d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α)
    (k : α → SubInstrument (B × HwReg X Z M) (C × HwReg X Z M) β) (c : β)
    (σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ)
    (h : ∀ a, DSupp G ((k a).branch c (d.branch a σ))) : DSupp G ((d.bind k).branch c σ) := by
  erw [DSubInstrument.branch_bind_apply]
  exact DSupp.tsum h

theorem dsupp_pure {G : Set (HwReg X Z M)} (a c : α) {σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (h : c = a → DSupp G σ) :
    DSupp G ((SubInstrument.pure a : SubInstrument (A × HwReg X Z M) (A × HwReg X Z M) α).branch c σ) := by
  by_cases hc : c = a
  · subst hc
    erw [SubInstrument.branch_pure_self]
    exact h rfl
  · rw [SubInstrument.branch_pure_of_ne hc, LinearMap.zero_apply]
    exact dsupp_zero G

theorem dsupp_frame {G : Set (HwReg X Z M)} (p : SubInstrument A B α) (a : α)
    {σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (h : DSupp G σ) :
    DSupp G ((p.frame (HwReg X Z M)).branch a σ) := by
  unfold DSupp dec
  erw [DSubInstrument.branch_frame_apply]
  rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp_amplifyLeft, LinearMap.comp_apply]
  exact QuerySupportedOn.amplify_snd (q := fun s : HwReg X Z M ↦ s) h _

/-- The decompressed branch of a call whose step is the Kraus map `K`: the step conjugated by the
decompression, between the relabellings of the call. -/
theorem dec_queryStep {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    (Cm : Matrix R.D R.D ℂ) (hC : Cm * Cm = 1) (i : spec.Port) (r : spec.Result i)
    (K : Matrix (spec.Out i × R.D) (spec.In i × R.D) ℂ) (hb : (R.step i).branch r = MatrixMap.conj K)
    {B' : QReg} (E : QReg) (ℓ : B' ≃ spec.In i × E) (ρ : Matrix (B' × R.D) (B' × R.D) ℂ) :
    (MatrixMap.conj Cm).amplifyLeft _ ((R.queryStep i E ℓ).branch r ρ) =
      (SubInstrument.relabel (queryEquivOut (spec.Out i) R.D E)).branch ()
        ((MatrixMap.conj (((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ Cm) * K *
          ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ Cm))).amplify E
          ((SubInstrument.relabel (queryEquivIn ℓ R.D)).branch ()
            ((MatrixMap.conj Cm).amplifyLeft B' ρ))) := by
  rw [queryStep_branch_apply, DSubInstrument.branch_frame_apply, hb]
  have e1 := LinearMap.congr_fun (intertwines_relabel_queryEquivOut (MatrixMap.conj Cm)
    (spec.Out i) E ()) ((MatrixMap.conj K).amplify E
      ((SubInstrument.relabel (queryEquivIn ℓ R.D)).branch () ρ))
  have e2 := LinearMap.congr_fun (intertwines_relabel_queryEquivIn (MatrixMap.conj Cm) ℓ ()) ρ
  simp only [LinearMap.comp_apply] at e1 e2
  rw [← e1, e2]
  congr 1
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, amplify_conj_conj, amplify_conj_conj]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, hC, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]

/-- Support of the decompressed branch of a call, from the entries of the decompressed step. -/
theorem qso_dec_queryStep {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    (Cm : Matrix R.D R.D ℂ) (hC : Cm * Cm = 1) (i : spec.Port) (r : spec.Result i)
    (K : Matrix (spec.Out i × R.D) (spec.In i × R.D) ℂ) (hb : (R.step i).branch r = MatrixMap.conj K)
    {T T' : Set R.D}
    (hK : ∀ a' a, (((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ Cm) * K *
      ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ Cm)) a' a ≠ 0 → a.2 ∈ T → a'.2 ∈ T')
    {B' : QReg} (E : QReg) (ℓ : B' ≃ spec.In i × E) {ρ : Matrix (B' × R.D) (B' × R.D) ℂ}
    (h : QuerySupportedOn (fun m : B' × R.D ↦ m.2) T ((MatrixMap.conj Cm).amplifyLeft B' ρ)) :
    QuerySupportedOn (fun m : (spec.Out i × E) × R.D ↦ m.2) T'
      ((MatrixMap.conj Cm).amplifyLeft _ ((R.queryStep i E ℓ).branch r ρ)) := by
  rw [dec_queryStep R Cm hC i r K hb E ℓ ρ]
  have h₁ := (h.branch_relabel (queryEquivIn ℓ R.D)).imp
    (q' := fun m : (spec.In i × R.D) × E ↦ m.1.2) (S' := T) fun m hm ↦ by
      obtain ⟨y, rfl⟩ := (queryEquivIn ℓ R.D).surjective m
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In i × R.D ↦ m.2)
    (q' := fun m : spec.Out i × R.D ↦ m.2) (fun σ hσ ↦ QuerySupportedOn.conj hσ hK) h₁
  refine (h₂.branch_relabel (queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

/-- A cell fresh in the compressed basis has no decompressed `⊥`: the compression maps the empty
cell to the uniform superposition of values. -/
theorem dsupp_nobot_of_fresh {z : Z} {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (h : Fresh z ρ) : DSupp {s | content z s ≠ none} ρ := by
  unfold DSupp Supp dec
  rw [MatrixMap.amplifyLeft_conj]
  refine QuerySupportedOn.conj h fun a' a hK ha ↦ ?_
  obtain ⟨b', s'⟩ := a'
  obtain ⟨b, s⟩ := a
  obtain ⟨-, hK'⟩ := one_kronecker_ne_zero hK
  rw [compressReg, kroneckerMap_apply] at hK'
  have hW : s'.2 = s.2 := by
    by_contra hne
    exact hK' (by rw [Matrix.one_apply_ne hne, mul_zero])
  have hD := left_ne_zero_of_mul hK'
  rw [compressDbs, kroneckerMap_apply] at hD
  have hh := left_ne_zero_of_mul hD
  rw [compressAll, piKron_apply] at hh
  have hz := (Finset.prod_ne_zero_iff.mp hh) z (Finset.mem_univ z)
  change (s'.2.1.1 z).or (s'.1.1 z) ≠ none
  rw [hW, show s.2.1.1 z = none from ha.1, Option.none_or]
  intro hn
  rw [hn, show s.1.1 z = none from ha.2] at hz
  exact hz (cellCompress_none_none X)

/-- The decompressed read of `h` at `z` keeps the databases and the hardwired cells, and its
outcome is the decompressed content of `z`. -/
theorem decRead_ne_zero {z : Z} {upd : M → Option X → M} {r : Option X × M}
    {a' a : Unit × HwReg X Z M}
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M) * hwReadKraus (.readH z upd) r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M)) a' a ≠ 0) :
    a'.2.1 = a.2.1 ∧ a'.2.2.1 = a.2.2.1 ∧ content z a.2 = r.1 := by
  rw [hwReadKraus_readH, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul] at h
  obtain ⟨-, h'⟩ := one_kronecker_ne_zero h
  rw [compressReg, readKrausH, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec,
    clsKraus_apply] at h'
  split_ifs at h' with hc
  · obtain ⟨hD, hhit⟩ := compressDbs_readH_ne_zero h'
    exact ⟨hD, by rw [hc.2], hhit⟩
  · exact absurd rfl h'

/-- The decompressed record keeps the databases and the hardwired cells. -/
theorem decRecord_ne_zero {S : Type} [Fintype S] [DecidableEq S] {T : Finset S}
    {m : Finset S × M} {a' a : Unit × HwReg X Z (Finset S × M)}
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M)) * recKraus (X := X) (Z := Z) T m *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z (Finset S × M))) a' a ≠ 0) :
    a'.2.1 = a.2.1 ∧ a'.2.2.1 = a.2.2.1 := by
  rw [recKraus, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] at h
  obtain ⟨-, h'⟩ := one_kronecker_ne_zero h
  rw [compressReg, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec, clsKraus_apply] at h'
  split_ifs at h' with hc
  · rw [Matrix.mul_one, compressDbs_mul_self] at h'
    refine ⟨?_, by rw [hc.2]⟩
    by_contra hne
    exact h' (Matrix.one_apply_ne hne)
  · exact absurd rfl h'

end dec

/-! ## The ports of the comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {B E : QReg}

theorem dbFree_content (z : Z) (P : Option X → Prop) :
    DbFree {s : HwReg X Z (Finset S × M) | P (content z s)} := fun s s' hs h1 h2 ↦ by
  change P ((s'.2.1.1 z).or (s'.1.1 z))
  rw [h1, h2]
  exact hs

/-- (a) A read of a cell in `C` keeps every support property local off `C`. -/
theorem supp_read {C : Set Z} {G : Set (HwReg X Z (Finset S × M))} (hG : Local C G) {z : Z}
    (hz : z ∈ C) (upd : Finset S × M → Option X → Finset S × M)
    (r : (recHwSpec X Z S M).Result (readPort z upd))
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : Supp G ρ) :
    Supp G (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ).branch r ρ) :=
  querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) _ r
    (fun σ hσ ↦ by
      rw [show ((runtimeR (X := X) (Z := Z) m₀).step (readPort z upd)).branch r =
        MatrixMap.conj (hwReadKraus (.readH z upd) r) from
          spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r]
      exact supp_conj_readH hG hz upd r hσ) E ℓ hρ

/-- (a) A record keeps every support property not looking at the memory. -/
theorem supp_record {C : Set Z} {G : Set (HwReg X Z (Finset S × M))} (hG : Local C G)
    (T : Finset S) (r : (recHwSpec X Z S M).Result (.inr T))
    (ℓ : B ≃ (recHwSpec X Z S M).In (.inr T) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : Supp G ρ) :
    Supp G (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr T) E ℓ).branch r ρ) :=
  querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) _ r
    (fun σ hσ ↦ by
      rw [show ((runtimeR (X := X) (Z := Z) m₀).step (.inr T)).branch r =
        MatrixMap.conj (recKraus T r) from recStep_branch T r]
      refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
      obtain ⟨h1, h2⟩ := recKraus_ne_zero (X := X) (Z := Z) hK
      exact hG _ _ hm h2 (by rw [h1]) fun x _ ↦ by rw [h1]) E ℓ hρ

/-- (b) A decompressed read keeps the databases and the hardwired cells and reports the
decompressed content of the cell. -/
theorem dsupp_read {G : Set (HwReg X Z (Finset S × M))} (hG : DbFree G) (z : Z)
    (upd : Finset S × M → Option X → Finset S × M)
    (r : (recHwSpec X Z S M).Result (readPort z upd))
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : DSupp G ρ) :
    DSupp (G ∩ {s | content z s = r.1})
      (((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ).branch r ρ) :=
  qso_dec_queryStep (runtimeR (X := X) (Z := Z) m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self (readPort z upd) r (hwReadKraus (.readH z upd) r)
    (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r)
    (fun a' a hK ha ↦ by
      obtain ⟨h1, h2, h3⟩ := decRead_ne_zero hK
      refine ⟨hG _ _ ha h1 h2, ?_⟩
      change (a'.2.2.1.1 z).or (a'.2.1.1 z) = r.1
      rw [h1, h2]
      exact h3) E ℓ hρ

/-- (b) A decompressed record keeps the databases and the hardwired cells. -/
theorem dsupp_record {G : Set (HwReg X Z (Finset S × M))} (hG : DbFree G) (T : Finset S)
    (r : (recHwSpec X Z S M).Result (.inr T)) (ℓ : B ≃ (recHwSpec X Z S M).In (.inr T) × E)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hρ : DSupp G ρ) :
    DSupp G (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr T) E ℓ).branch r ρ) :=
  qso_dec_queryStep (runtimeR (X := X) (Z := Z) m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self (.inr T) r (recKraus T r) (recStep_branch T r)
    (fun a' a hK ha ↦ by
      obtain ⟨h1, h2⟩ := decRecord_ne_zero hK
      exact hG _ _ ha h1 h2) E ℓ hρ

theorem lossless_read (z : Z) (upd : Finset S × M → Option X → Finset S × M)
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E) :
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ).Lossless :=
  lossless_queryStep _ (DSubInstrument.lossless_ofKraus _ (sum_readKrausH z upd)) E ℓ

end runtime

/-! ## The scan of the signer -/

section scan

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (A : PublicParameter) (d : PublicData) (msg : Message) {B : QReg}

/-- The decompressed window reports the transcript `tr`: every cell read in `tr` reads as its
reported output. -/
def Rep (tr : List (Base × HashOutput)) :
    Set (HwReg DigestResponse Address (Finset S × Selector.Memory)) :=
  {s | ∀ q ∈ tr, Qrom.Graph.out ((content (cell A d msg q.1) s).getD 0) = q.2}

theorem dbFree_rep (tr : List (Base × HashOutput)) : DbFree (Rep (S := S) A d msg tr) :=
  fun s s' hs h1 h2 q hq ↦ by
    have e : content (cell A d msg q.1) s' = content (cell A d msg q.1) s := by
      change (s'.2.1.1 _).or (s'.1.1 _) = (s.2.1.1 _).or (s.1.1 _)
      rw [h1, h2]
    rw [e]
    exact hs q hq

theorem run_ask' (x : Input) :
    (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x)) =
    ((runtimeR (X := DigestResponse) (Z := Address) m₀).queryStep
      (readPort (S := S) (address x.val) fun m o ↦ (m.1, Selector.step A x m.2 o)) B
      (readIn (S := S) (address x.val) (fun m o ↦ (m.1, Selector.step A x m.2 o)) B)).bind fun r ↦
        ((SubInstrument.relabel (readOut (S := S) (address x.val)
          (fun m o ↦ (m.1, Selector.step A x m.2 o)) B)).frame _).bind fun _ ↦
            SubInstrument.pure (Qrom.Graph.out (r.1.getD 0)) :=
  (run_ask v m₀ A x).trans (run_read (good := fun _ ↦ True) v m₀ (B := B) (address x.val)
    (Selector.step A x) (fun o ↦ Qrom.Graph.out (o.getD 0)))

theorem keepsS_ask (x : Input) {C : Set Address}
    {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))} (hG : Local C G)
    (hx : address x.val ∈ C) :
    KeepsS G ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))) := by
  rw [run_ask']
  exact KeepsS.bind (fun r σ hσ ↦ supp_read m₀ hG hx _ r _ hσ) fun r ↦
    KeepsS.bind (keepsS_frame G _) fun _ ↦ keepsS_pure G _

theorem dsupp_ask (x : Input) {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))}
    (hG : DbFree G) (y : HashOutput)
    {σ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ} (hσ : DSupp G σ) :
    DSupp (G ∩ {s | Qrom.Graph.out ((content (address x.val) s).getD 0) = y})
      (((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (Staged.ask (D := D) A B x))).branch y σ) := by
  rw [run_ask']
  refine dsupp_bind _ _ y σ fun r ↦ dsupp_bind _ _ y _ fun _ ↦ dsupp_pure _ y fun hy ↦
    dsupp_frame _ _ ((dsupp_read m₀ hG _ _ r _ hσ).mono ?_)
  rintro s ⟨hs, hc⟩
  refine ⟨hs, ?_⟩
  change Qrom.Graph.out ((content (address x.val) s).getD 0) = y
  rw [show content (address x.val) s = r.1 from hc]
  exact hy.symm

/-- **(a) Untouched cells.** Every support property that sees only the hardwired cells, the
databases of `k` and `k'` and the cells of `h` outside `C` survives the scan to any transcript
whose cells lie in `C`. -/
theorem supp_scan (bs : List Base) (tr : List (Base × HashOutput)) {C : Set Address}
    {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))} (hG : Local C G)
    (htr : ∀ q ∈ tr, cell A d msg q.1 ∈ C)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ} (hρ : Supp G ρ) :
    Supp G ((scanRun v m₀ A d msg bs).branch tr ρ) := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanRun_nil]
    exact keepsS_pure G _ tr ρ hρ
  | cons b bs ih =>
    rw [scanRun_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine Supp.tsum fun y ↦ ?_
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      by_cases ht : tr = [(b, y)]
      · subst ht
        erw [SubInstrument.branch_pure_self]
        exact keepsS_ask v m₀ A _ hG (htr (b, y) List.mem_cons_self) y _ hρ
      · rw [SubInstrument.branch_pure_of_ne ht, LinearMap.zero_apply]
        exact supp_zero G
    · simp only [ite_eq_right hy]
      rw [SubInstrument.branch_map_apply]
      refine Supp.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      rw [← ht] at htr
      exact ih t.1 (fun q hq ↦ htr q (List.mem_cons_of_mem _ hq))
        (keepsS_ask v m₀ A _ hG (htr (b, y) List.mem_cons_self) y _ hρ)

/-- **(b) Decompressed contents.** Every property of the decompressed databases and the
hardwired cells survives the scan, and every cell read in the returned transcript reads as the
reported output, failed (exhausted) transcripts included. -/
theorem dsupp_scan (bs : List Base) (tr : List (Base × HashOutput))
    {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))} (hG : DbFree G)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ} (hρ : DSupp G ρ) :
    DSupp (G ∩ Rep A d msg tr) ((scanRun v m₀ A d msg bs).branch tr ρ) := by
  induction bs generalizing tr G ρ with
  | nil =>
    rw [scanRun_nil]
    refine dsupp_pure (G := G ∩ Rep A d msg tr) [] tr fun h ↦
      DSupp.mono (G' := G ∩ Rep A d msg tr) (fun s hs ↦ ⟨hs, ?_⟩) hρ
    subst h
    intro q hq
    simp at hq
  | cons b bs ih =>
    rw [scanRun_cons]
    refine dsupp_bind _ _ tr ρ fun y ↦ ?_
    have hσ := dsupp_ask v m₀ A (digestInput A d msg b) hG y hρ
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      refine dsupp_pure _ tr fun ht ↦ hσ.mono ?_
      subst ht
      rintro s ⟨hs, hc⟩
      refine ⟨hs, fun q hq ↦ ?_⟩
      rw [List.mem_singleton] at hq
      subst hq
      exact hc
    · simp only [ite_eq_right hy]
      erw [SubInstrument.branch_map_apply]
      refine DSupp.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      refine (ih t.1 (G := G ∩ {s | Qrom.Graph.out
        ((content (address (digestInput A d msg b).val) s).getD 0) = y})
        (hG.inter (dbFree_content (S := S) (address (digestInput A d msg b).val)
          (fun o ↦ Qrom.Graph.out (o.getD 0) = y))) hσ).mono ?_
      rintro s ⟨⟨hs, hc⟩, hr⟩
      refine ⟨hs, fun q hq ↦ ?_⟩
      rw [← ht] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc
      · exact hr q hq

/-- **(c) Repeated scans.** From a substate whose decompressed window already reports a stopped
transcript `grindR digestLands g bs`, the scan returns that transcript: every other transcript
has the zero branch. -/
theorem scan_fixed (bs : List Base) (g : Base → HashOutput)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ}
    (hρ : DSupp (Rep A d msg (grindR digestLands g bs)) ρ) (tr : List (Base × HashOutput))
    (hne : tr ≠ grindR digestLands g bs) :
    (scanRun v m₀ A d msg bs).branch tr ρ = 0 := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanRun_nil]
    exact LinearMap.congr_fun (SubInstrument.branch_pure_of_ne hne) ρ
  | cons b bs ih =>
    have hg : grindR digestLands g (b :: bs) =
        (b, g b) :: if digestLands (g b) then [] else grindR digestLands g bs := rfl
    have hfix := dsupp_ask v m₀ A (digestInput A d msg b) (dbFree_rep A d msg _) (g b) hρ
    rw [scanRun_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    by_cases hyg : y = g b
    · subst hyg
      by_cases hy : digestLands (g b) = true
      · simp only [ite_eq_left hy]
        rw [hg, ite_eq_left hy] at hne
        exact LinearMap.congr_fun (SubInstrument.branch_pure_of_ne hne) _
      · simp only [ite_eq_right hy]
        rw [hg, ite_eq_right hy] at hne hρ hfix
        erw [SubInstrument.branch_map_apply]
        refine (tsum_congr fun t ↦ ?_).trans tsum_zero
        have ht : (b, g b) :: t.1 = tr := t.2
        refine ih (hfix.mono ?_) t.1 fun h ↦ hne (by rw [← ht, h])
        rintro s ⟨hs, -⟩ q hq
        exact hs q (List.mem_cons_of_mem _ hq)
    · have h0 : ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B (digestInput A d msg b)))).branch y ρ = 0 := by
        refine eq_zero_of_dsupp_empty ((dsupp_ask v m₀ A (digestInput A d msg b)
          (dbFree_rep A d msg _) y hρ).mono ?_)
        rintro s ⟨hs, hc⟩
        exact hyg (hc.symm.trans (hs (b, g b) (by rw [hg]; exact List.mem_cons_self)))
      rw [h0, map_zero]

theorem lossless_ask (x : Input) :
    ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))).Lossless := by
  rw [run_ask']
  exact (lossless_read m₀ _ _ _).bind
    fun _ ↦ ((SubInstrument.lossless_relabel _).frame _).bind fun _ ↦ DSubInstrument.lossless_ret _ _

/-- The scan loses no weight. -/
theorem lossless_scan (bs : List Base) : (scanRun v m₀ A d msg (B := B) bs).Lossless := by
  induction bs with
  | nil =>
    rw [scanRun_nil]
    exact DSubInstrument.lossless_ret _ _
  | cons b bs ih =>
    rw [scanRun_cons]
    refine (lossless_ask v m₀ A _).bind fun y ↦ ?_
    split
    · exact DSubInstrument.lossless_ret _ _
    · rw [SubInstrument.map_eq_bind_pure]
      exact ih.bind fun _ ↦ DSubInstrument.lossless_ret _ _

/-- **(c) Repeated scans keep the whole weight on the fixed transcript.** -/
theorem wt_scan_fixed (bs : List Base) (g : Base → HashOutput)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : DSupp (Rep A d msg (grindR digestLands g bs)) ρ.matrix) :
    Cut.wt ((scanRun v m₀ A d msg bs).post ρ (grindR digestLands g bs)) = Cut.wt ρ := by
  have h := pay_one_of_lossless (lossless_scan v m₀ A d msg (B := B) bs) ρ
  rw [pay, tsum_eq_single (grindR digestLands g bs) fun tr htr ↦ by
    rw [Cut.wt, DSubInstrument.matrix_post, scan_fixed v m₀ A d msg bs g hρ tr htr,
      Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, zero_mul]] at h
  rwa [mul_one] at h

theorem keepsS_fetch {α : Type} (f : Fetch D α) {C : Set Address}
    {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))} (hG : Local C G) :
    KeepsS G ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () :
        Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit))) := by
  rw [run_fetch]
  exact KeepsS.bind (fun r σ hσ ↦ supp_record m₀ hG _ r _ hσ) fun _ ↦
    KeepsS.bind (keepsS_frame G _) fun _ ↦ keepsS_pure G _

theorem dsupp_fetch {α : Type} (f : Fetch D α)
    {G : Set (HwReg DigestResponse Address (Finset S × Selector.Memory))} (hG : DbFree G)
    {σ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ} (hσ : DSupp G σ) :
    DSupp G (((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () :
        Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit))).branch () σ) := by
  rw [run_fetch]
  exact dsupp_bind _ _ () σ fun r ↦ dsupp_bind _ _ () _ fun _ ↦ dsupp_pure _ () fun _ ↦
    dsupp_frame _ _ (dsupp_record m₀ hG _ r _ hσ)

end scan

/-! ## Scanned substates of a request -/

section scanned

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance storeDecTrial [Params] : DecidableEq (Finset Coord × Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

variable (p : Profile) (P : Word) (w : @Staged.World p.params) (m : Req) (u : Word) {A : QReg}

/-- **(a)** Every compressed support property looking only at the hardwired cells, the
databases of `k`, `k'` and the cells of `h` outside `C` survives the disclosure and the scan to
any transcript whose cells lie in `C`. -/
theorem supp_scanned (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {C : Set Address} {G : Set (@Staged.Store p.params)}
    (hG : letI := p.params; Local C G)
    (htr : letI := p.params
      ∀ q ∈ tr, cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1 ∈ C)
    (hρ : letI := p.params; Supp G ρ.matrix) :
    letI := p.params
    Supp G (scanned p P w m u ρ tr).matrix := by
  let _ := p.params
  exact supp_scan w Staged.empty _ _ _ _ tr hG htr
    (keepsS_fetch w Staged.empty (Staged.schedule p P (tab w)).initial hG () ρ.matrix hρ)

/-- **(a) on a retained input**: for a set `G` chosen for the transcript `tr`, the scanned
substate of `Cut.retain {a | a.2 ∈ G} ρ` is supported in `G`. -/
theorem supp_scanned_retain (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {C : Set Address} (G : Set (@Staged.Store p.params))
    (hG : letI := p.params; Local C G)
    (htr : letI := p.params
      ∀ q ∈ tr, cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1 ∈ C) :
    letI := p.params
    Supp G (scanned p P w m u
      (@Cut.retain (A × (@Rt p.params).D) _ _ {a | a.2 ∈ G} ρ) tr).matrix := by
  let _ := p.params
  exact supp_scanned p P w m u _ tr hG htr (supp_retain G ρ)

/-- **(b)** Every property of the decompressed databases and the hardwired cells survives the
disclosure and the scan, and every cell read in `tr` reads as its reported output. -/
theorem dsupp_scanned (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {G : Set (@Staged.Store p.params)}
    (hG : letI := p.params; DbFree G) (hρ : letI := p.params; DSupp G ρ.matrix) :
    letI := p.params
    DSupp (G ∩ Rep (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) tr)
      (scanned p P w m u ρ tr).matrix := by
  let _ := p.params
  exact dsupp_scan w Staged.empty _ _ _ _ tr hG
    (dsupp_fetch w Staged.empty (Staged.schedule p P (tab w)).initial hG hρ)

/-- **(b) under no decompressed `⊥`**: a cell read in `tr` whose decompressed content was not
`⊥` holds, after the scan, exactly the value reported in `tr`. -/
theorem dsupp_scanned_value (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {q : Base × HashOutput} (hq : q ∈ tr)
    (hnb : letI := p.params
      DSupp {s | content (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1) s ≠
        none} ρ.matrix) :
    letI := p.params
    DSupp {s | content (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1) s =
      some (bitsEquiv 256 q.2)} (scanned p P w m u ρ tr).matrix := by
  let _ := p.params
  refine (dsupp_scanned p P w m u ρ tr (dbFree_content _ (fun o ↦ o ≠ none)) hnb).mono ?_
  rintro s ⟨hs, hr⟩
  have hv := hr q hq
  change content _ s ≠ none at hs
  change content _ s = some (bitsEquiv 256 q.2)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hs
  rw [hx] at hv ⊢
  rw [← hv]
  exact congrArg some ((bitsEquiv 256).apply_symm_apply x).symm

/-- **(b) on a first request**: on fresh support, every window cell read in `tr` holds, after
the scan, exactly the value reported in `tr`. -/
theorem dsupp_scanned_fresh (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {q : Base × HashOutput} (hq : q ∈ tr)
    (hρ : letI := p.params
      Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1) ρ.matrix) :
    letI := p.params
    DSupp {s | content (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1) s =
      some (bitsEquiv 256 q.2)} (scanned p P w m u ρ tr).matrix := by
  let _ := p.params
  exact dsupp_scanned_value p P w m u ρ tr hq (dsupp_nobot_of_fresh hρ)

/-- **(c)** If the decompressed window already reports the stopped transcript
`grindR digestLands g window` (a repeated request), every other transcript has zero branch... -/
theorem scanned_fixed (ρ : SubState (A × (@Rt p.params).D)) (g : Base → HashOutput)
    (hρ : letI := p.params
      DSupp (Rep (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m)
        (grindR digestLands g (window id (base u) (limit p)))) ρ.matrix)
    (tr : List (Base × HashOutput))
    (hne : letI := p.params; tr ≠ grindR digestLands g (window id (base u) (limit p))) :
    (scanned p P w m u ρ tr).matrix = 0 := by
  let _ := p.params
  exact scan_fixed w Staged.empty _ _ _ _ g
    (dsupp_fetch w Staged.empty (Staged.schedule p P (tab w)).initial (dbFree_rep _ _ _ _) hρ) tr hne

/-- **(c)** ... and the fixed transcript keeps the whole weight. -/
theorem wt_scanned_fixed (ρ : SubState (A × (@Rt p.params).D)) (g : Base → HashOutput)
    (hρ : letI := p.params
      DSupp (Rep (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m)
        (grindR digestLands g (window id (base u) (limit p)))) ρ.matrix) :
    letI := p.params
    Cut.wt (scanned p P w m u ρ (grindR digestLands g (window id (base u) (limit p)))) =
      Cut.wt ρ := by
  let _ := p.params
  have hf := lossless_fetch (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) (B := A) w
    Staged.empty (Staged.schedule p P (tab w)).initial
  have e3 : Cut.wt ((requestFetch p P w (A := A)).post ρ ()) = Cut.wt ρ := wt_post_unit hf ρ
  rw [← e3]
  exact wt_scan_fixed w Staged.empty _ _ _ _ g _
    (dsupp_fetch w Staged.empty (Staged.schedule p P (tab w)).initial (dbFree_rep _ _ _ _) hρ)

end scanned

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
