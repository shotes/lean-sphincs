module

public import Proof.Quantum.Read.Recorded
public import Proof.Quantum.Read.Sqrt
public import Proof.Quantum.Sponge.Oracle.Hardwired.Persistence
public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed

@[expose] public section

/-!
# Reads that keep the memory, held at the end: the leaf of a projected game

A program over an extension of the hardwired runtime that makes only reads keeping the memory
(`KeepUpd`) is, in the decompressed basis, a sequence of diagonal projections: the read of cell `q`
with outcome `o` projects on the registers whose view `hwView W D` holds `o` at `q`
(`decomp_read_ne_zero`, `supp_conj_read`). Along a path of outcomes the decompressed state is
therefore supported on the databases with no empty cell whose view holds the log of the path
(`Held`), and at the end Read's `readsRecorded` puts the compressed weight on the registers whose
view holds the log, up to `readError`.

* `Held G x L`: every call of `x` is a read keeping the memory, and at every leaf `a` reached with
  the log `L ++ path` the classical property `G (L ++ path) a` holds.
* `tsum_indicator_le`: for `G L a := a ∈ W → (counts of L bounded) ∧ (every register in the
  classical invariant `Inv` whose view holds `L` is in `B`)`, from an operator whose decompressed
  form is supported on the databases with no empty cell holding `L` and on `Inv`,
  `∑_{a ∈ W} tr (x_a ρ) ≤ ∑_a potential B (x_a ρ) + readError · tr ρ`.
* `outcomeMeasure_le_eventWeight`: the same with the outcome measure and the event weight.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open Matrix IPFunctor OracleSpec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open scoped Kronecker ComplexOrder ENNReal

section read

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- The cell a read port reads, as a classical query. -/
def query : HwRead X Z M → SpongeQuery X Z
  | .readH z _ => .h z
  | .readK x _ => .k x
  | .readK' x _ => .k' x

/-- The value a read reports. -/
def out : (c : HwRead X Z M) → c.Result → Option (spongeOSpec X Z (query c))
  | .readH _ _, r => r.1
  | .readK _ _, r => r.1
  | .readK' _ _, r => r.1

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

/-- **A read keeping the memory, in the decompressed basis, is a diagonal projection** on the
registers whose view holds the outcome at the read cell. -/
theorem decomp_read_ne_zero (c : HwRead X Z M) (hk : KeepUpd c) (r : c.Result)
    {a b : Unit × HwReg X Z M}
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M) * hwReadKraus c r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M)) a b ≠ 0) :
    a.2 = b.2 ∧ dbAns (hwView b.2.2.1 b.2.1) (query c) = out c r := by
  cases c with
  | readH z upd =>
    rw [hwReadKraus, readKrausH, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, compressReg, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec] at h
    have h1 := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) h).2
    rw [clsKraus_apply] at h1
    split_ifs at h1 with hc
    · obtain ⟨hD, hv⟩ := compressDbs_readH_ne_zero h1
      refine ⟨Prod.ext hD ?_, hv⟩
      rw [hc.2, show upd r.2 r.1 = r.2 from hk _ _, ← hc.1]
    · exact absurd rfl h1
  | readK x upd =>
    rw [hwReadKraus, readKrausK, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, compressReg, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec] at h
    have h1 := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) h).2
    rw [clsKraus_apply] at h1
    split_ifs at h1 with hc
    · obtain ⟨hD, hv⟩ := compressDbs_readK_ne_zero h1
      refine ⟨Prod.ext hD ?_, hv⟩
      rw [hc.2, show upd r.2 r.1 = r.2 from hk _ _, ← hc.1]
    · exact absurd rfl h1
  | readK' x upd =>
    rw [hwReadKraus, readKrausK', ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, compressReg, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec] at h
    have h1 := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) h).2
    rw [clsKraus_apply] at h1
    split_ifs at h1 with hc
    · obtain ⟨hD, hv⟩ := compressDbs_readK'_ne_zero h1
      refine ⟨Prod.ext hD ?_, hv⟩
      rw [hc.2, show upd r.2 r.1 = r.2 from hk _ _, ← hc.1]
    · exact absurd rfl h1

/-- A read keeping the memory moves a decompressed support `S` into the registers of `S` whose
view holds the outcome. -/
theorem supp_conj_read (c : HwRead X Z M) (hk : KeepUpd c) (r : c.Result)
    (S : Set (HwReg X Z M)) {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ}
    (h : QuerySupportedOn (fun m : Unit × HwReg X Z M ↦ m.2) S σ) :
    QuerySupportedOn (fun m : Unit × HwReg X Z M ↦ m.2)
      {s | s ∈ S ∧ dbAns (hwView s.2.1 s.1) (query c) = out c r}
      (MatrixMap.conj (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M) * hwReadKraus c r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M)) σ) :=
  QuerySupportedOn.conj h fun a b hK hb ↦ by
    obtain ⟨he, hv⟩ := decomp_read_ne_zero c hk r hK
    show a.2 ∈ {s | s ∈ S ∧ dbAns (hwView s.2.1 s.1) (query c) = out c r}
    rw [he]
    exact ⟨hb, hv⟩

/-- A register with no empty database cell holds a value at every cell of its view. -/
theorem isSome_dbAns_hwView {s : HwReg X Z M} (hs : NoBotDb s.1) (q : SpongeQuery X Z) :
    (dbAns (hwView s.2.1 s.1) q).isSome := by
  rw [dbAns_hwView]
  cases q with
  | h z => cases s.2.1.1 z <;> simp [dbAns, hs.1 z]
  | k x => cases s.2.1.2.1 x <;> simp [dbAns, hs.2.1 x]
  | k' x => cases s.2.1.2.2 x <;> simp [dbAns, hs.2.2 x]

end read

/-! ## Calls in the decompressed basis -/

section calls

variable {spec : QuantumOracleSpec.{0, 0}}

/-- One call moves a support of the runtime register as its step does on that outcome. -/
theorem supp_queryStep (R : QuantumRuntime spec) (S S' : Set R.D) {A : QReg}
    (i : spec.Port) (r : spec.Result i)
    (hR : ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      QuerySupportedOn (fun m : spec.In i × R.D ↦ m.2) S σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ m.2) S' ((R.step i).branch r σ))
    (E : QReg) (ℓ : A ≃ spec.In i × E) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : QuerySupportedOn (fun m : A × R.D ↦ m.2) S ρ) :
    QuerySupportedOn (fun m : (spec.Out i × E) × R.D ↦ m.2) S'
      ((R.queryStep i E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In i × R.D ↦ m.2)
    (q' := fun m : spec.Out i × R.D ↦ m.2) (fun σ hσ ↦ hR σ hσ)
    (supportedOn_callInput R id S i E ℓ h)
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable (R : QuantumRuntime spec) (C : Matrix R.D R.D ℂ) (hC : C * C = 1) (hCh : Cᴴ = C)

include hC hCh in
/-- A call, conjugated by a Hermitian involution of the runtime register, is the call of the
conjugated runtime on the conjugated operator. -/
theorem conj_queryStep {A : QReg} (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E)
    (r : spec.Result i) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    MatrixMap.conj ((1 : Matrix (QReg.of (spec.Out i × E)) (QReg.of (spec.Out i × E)) ℂ) ⊗ₖ C)
        ((R.queryStep i E ℓ).branch r ρ) =
      ((conjReg R C hC hCh).queryStep i E ℓ).branch r
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ) := by
  have h := intertwines_queryStep (R₁ := R) (R₂ := conjReg R C hC hCh) (V := MatrixMap.conj C)
    (fun r ↦ by
      rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, conjReg_branch R C hC hCh,
        LinearMap.comp_assoc, LinearMap.comp_assoc, conj_one_kronecker_comp_self R C hC,
        LinearMap.comp_id]) E ℓ r
  have h' := LinearMap.congr_fun h ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj] at h'
  exact h'.symm

end calls

/-! ## The held leaves -/

section held

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {T : QuantumOracleSpec.{0, 0}} {Bq : QReg} {α : Type}

/-- **Every call is a read keeping the memory, and every leaf is held**: at a leaf `a` reached
with the log `L` (the outcomes of all reads so far, in order), `G L a`. Outcomes `none` impose
nothing (they have weight zero on operators with no empty decompressed cell). -/
def Held (G : QueryLog (spongeOSpec X Z) → α → Prop) :
    {A : QReg} → IFreeM (QuantumComp.toIPFunctor LocalSig.instruments ((hwSpec X Z M).sum T))
      (QuantumComp₂.Leaf Bq α) A → QueryLog (spongeOSpec X Z) → Prop
  | _, .pure ⟨rfl, a⟩, L => G L a
  | _, .liftBind (.prim _) k, L => ∀ b, Held G (k (ULift.up b)) L
  | _, .liftBind (.query (.inl (.inl (.inr c))) _ _) k, L =>
      KeepUpd c ∧ ∀ (r : c.Result) (v : spongeOSpec X Z (query c)), out c r = some v →
        Held G (k (ULift.up r)) (L ++ [⟨query c, v⟩])
  | _, .liftBind (.query _ _ _) _, _ => False

/-- Held leaves are monotone in the leaf property. -/
theorem Held.mono {G G' : QueryLog (spongeOSpec X Z) → α → Prop} (hG : ∀ L a, G L a → G' L a)
    {A : QReg} {x : QComp ((hwSpec X Z M).sum T) A Bq α} {L : QueryLog (spongeOSpec X Z)}
    (h : Held G x L) : Held G' x L := by
  induction x using QuantumComp₂.inductionOn generalizing L with
  | pure A a => exact hG L a h
  | primBind A Bq o k ih => exact fun b ↦ ih b (h b)
  | queryBind A Bq i E ℓ k ih =>
    rcases i with ((i | c) | c) | j
    · exact (h : False).elim
    · obtain ⟨hk, hc⟩ := (h : KeepUpd c ∧ ∀ (r : c.Result) (v : spongeOSpec X Z (query c)),
        out c r = some v → Held G (k r) (L ++ [⟨query c, v⟩]))
      exact ⟨hk, fun r v hv ↦ ih r (hc r v hv)⟩
    · exact (h : False).elim
    · exact (h : False).elim

/-- **Sequencing held programs**: if every leaf `a` of `x`, reached with the log `L'`, starts a
held continuation `k a` from `L'`, the sequence is held. -/
theorem Held.bind {β : Type} {Cq : QReg} {G : QueryLog (spongeOSpec X Z) → β → Prop} {A : QReg}
    {x : QComp ((hwSpec X Z M).sum T) A Bq α} {k : α → QComp ((hwSpec X Z M).sum T) Bq Cq β}
    {L : QueryLog (spongeOSpec X Z)} (h : Held (fun L' a ↦ Held G (k a) L') x L) :
    Held G (x.bind k) L := by
  induction x using QuantumComp₂.inductionOn generalizing L with
  | pure A a => exact h
  | primBind A Bq o k' ih => exact fun b ↦ ih b (h b)
  | queryBind A Bq i E ℓ k' ih =>
    rcases i with ((i | c) | c) | j
    · exact (h : False).elim
    · obtain ⟨hk, hc⟩ := (h : KeepUpd c ∧ ∀ (r : c.Result) (v : spongeOSpec X Z (query c)),
        out c r = some v → Held _ (k' r) (L ++ [⟨query c, v⟩]))
      exact ⟨hk, fun r v hv ↦ ih r (hc r v hv)⟩
    · exact (h : False).elim
    · exact (h : False).elim

/-- Relabelling the value of a held program. -/
theorem Held.map {β : Type} {G : QueryLog (spongeOSpec X Z) → β → Prop} {A : QReg} (f : α → β)
    {x : QComp ((hwSpec X Z M).sum T) A Bq α} {L : QueryLog (spongeOSpec X Z)}
    (h : Held (fun L' a ↦ G L' (f a)) x L) : Held G (x.map f) L := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Held.bind h

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] [Fintype M] in
/-- The decompression of every database cell keeps the hardwired cells and the memory. -/
theorem one_kron_compressReg_ne_zero {A : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [AddCommGroup X] [AddCommGroup Z] {a b : A × HwReg X Z M}
    (h : ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) a b ≠ 0) : a.2.2 = b.2.2 := by
  rw [kroneckerMap_apply, compressReg, kroneckerMap_apply] at h
  by_contra hne
  rw [Matrix.one_apply_ne hne, mul_zero, mul_zero] at h
  exact h rfl

omit [Nonempty X] [Nonempty Z] in
/-- An operator whose decompressed form vanishes vanishes. -/
theorem eq_zero_of_conj_eq_zero {A : Type} [Fintype A] [DecidableEq A]
    {σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (h : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) σ = 0) : σ = 0 := by
  have hCC : ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) *
      ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  have hCh : ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M)ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressReg]
  rw [MatrixMap.conj_apply, hCh] at h
  have e := congrArg (fun N ↦ ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) * N *
    ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M)) h
  simp only [← Matrix.mul_assoc, hCC, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero] at e
  rwa [Matrix.mul_assoc, hCC, Matrix.mul_one] at e

/-- The potential of an event of the hardwired register is the weight of the diagonal on it. -/
theorem potential_hwProjector_eq {A : Type} [Fintype A] [DecidableEq A]
    (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    potential (hwProjector B) ρ =
      ENNReal.ofReal (∑ x, if x.2 ∈ B then (ρ x x).re else 0) := by
  have hQ : (1 : Matrix A A ℂ) ⊗ₖ hwProjector B =
      diagonal fun x : A × HwReg X Z M ↦ if x.2 ∈ B then (1 : ℂ) else 0 := by
    rw [hwProjector, labelProjector, one_kron_diagonal_snd]
    congr 1
    funext x
    simp
  rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, hQ, diagonal_conjTranspose]
  congr 1
  simp only [Matrix.trace, diag_apply, mul_diagonal, diagonal_mul, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- **A held leaf**: from an operator whose decompressed form is supported on the databases with
no empty cell whose view holds the log, and on the invariant `Inv` of the hardwired cells and
memory, if every register of `Inv` whose view holds the log is in `B`, the trace is at most the
potential of `B` plus `readError` times the trace. -/
theorem leaf_le {A : Type} [Fintype A] [DecidableEq A] (B : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (Inv : Hw X Z × M → Prop) (log : QueryLog (spongeOSpec X Z))
    {lh lk lk' : ℕ} (hh : readCount .h log ≤ lh) (hk : readCount .k log ≤ lk)
    (hk' : readCount .k' log ≤ lk')
    (hB : ∀ s : HwReg X Z M, Inv s.2 → DbReg.Agrees log (hwView s.2.1 s.1) → s ∈ B)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | (NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1)) ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ENNReal.ofReal ρ.trace.re ≤ potential (hwProjector B) ρ +
      ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.trace.re := by
  set C1 := (1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M with hC1
  have hCh : C1ᴴ = C1 := by
    rw [hC1, conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressReg]
  have hCC : C1 * C1 = 1 := by
    rw [hC1, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  have hrec := readsRecorded log hh hk hk' hρ (hs.mono fun s h ↦ h.1)
  -- the compressed operator is supported on the invariant
  have hρC : ρ = MatrixMap.conj C1 (MatrixMap.conj C1 ρ) := by
    rw [MatrixMap.conj_apply, MatrixMap.conj_apply, hCh, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hCC, Matrix.one_mul, Matrix.mul_assoc, hCC, Matrix.mul_one]
  have hInv : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2.2) {p | Inv p} ρ := by
    rw [hρC]
    refine QuerySupportedOn.conj hs fun a b hK hb ↦ ?_
    show Inv a.2.2
    rw [one_kron_compressReg_ne_zero hK]
    exact hb.2
  have hA : (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * ρ).trace.re ≤
      ∑ x, if x.2 ∈ B then (ρ x x).re else 0 := by
    rw [agreeReg, one_kron_diagonal_snd]
    simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hnn : 0 ≤ (ρ x x).re := (Complex.le_def.mp (hρ.diag_nonneg (i := x))).1
    by_cases h0 : ρ x x = 0
    · simp [h0]
    · have hI : Inv x.2.2 := (hInv x x h0).1
      split_ifs with h1 h2
      · simp
      · exact absurd (hB x.2 hI h1) h2
      · simp [hnn]
      · simp
  rw [potential_hwProjector_eq]
  have he : 0 ≤ readError X Z lh lk lk' := by
    unfold readError
    positivity
  have ht : 0 ≤ ρ.trace.re := hρ.trace_re_nonneg
  rw [← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (Finset.sum_nonneg fun x _ ↦ by
    split_ifs
    · exact (Complex.le_def.mp (hρ.diag_nonneg (i := x))).1
    · exact le_rfl) (mul_nonneg he ht)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [hrec, hA]

variable (W₀ : Hw X Z) (m₀ : M)
  (step' : ∀ j : T.Port, SubInstrument (T.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
    (T.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (T.Result j))

/-- The hardwired runtime extended by further ports. -/
noncomputable abbrev Rt : QuantumRuntime ((hwSpec X Z M).sum T) :=
  (spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step'

/-- The decompressed read step of the extended hardwired runtime. -/
theorem supp_read_step (c : HwRead X Z M) (hk : KeepUpd c) (r : c.Result)
    (S : Set (HwReg X Z M))
    (σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ)
    (h : QuerySupportedOn (fun m : Unit × HwReg X Z M ↦ m.2) S σ) :
    QuerySupportedOn (fun m : Unit × HwReg X Z M ↦ m.2)
      {s | s ∈ S ∧ dbAns (hwView s.2.1 s.1) (query c) = out c r}
      (((conjReg ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step') (compressReg X Z M)
        compressReg_mul_self conjTranspose_compressReg).step (.inl (.inl (.inr c)))).branch r σ) := by
  have e := LinearMap.congr_fun (conjReg_branch ((spongeHardwiredRuntime X Z W₀ m₀).extend
    (t := T) step') (compressReg X Z M) compressReg_mul_self conjTranspose_compressReg
    (.inl (.inl (.inr c))) r) σ
  have e2 : (((spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step').step
      (.inl (.inl (.inr c)))).branch r = MatrixMap.conj (hwReadKraus c r) :=
    spongeHardwiredRuntime_step_read W₀ m₀ c r
  rw [e]
  erw [LinearMap.comp_apply, LinearMap.comp_apply, e2]
  erw [conj_one_kron_conj_apply]
  exact supp_conj_read c hk r S h

/-- The leaf predicate: on the winning values, the log is short and every register of the
invariant whose view holds it is in the event. -/
def LeafGood (B : Set (HwReg X Z M)) (Inv : Hw X Z × M → Prop) (W : Set α) (lh lk lk' : ℕ)
    (L : QueryLog (spongeOSpec X Z)) (a : α) : Prop :=
  a ∈ W → readCount .h L ≤ lh ∧ readCount .k L ≤ lk ∧ readCount .k' L ≤ lk' ∧
    ∀ s : HwReg X Z M, Inv s.2 → DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B

/-- **The held reads, summed over the winning values.** -/
theorem tsum_indicator_le (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (Inv : Hw X Z × M → Prop) (W : Set α) (lh lk lk' : ℕ) {A : QReg}
    (x : QComp ((hwSpec X Z M).sum T) A Bq α) (L : QueryLog (spongeOSpec X Z))
    (hx : Held (LeafGood B Inv W lh lk lk') x L)
    (ρ : Matrix (A × (Rt W₀ m₀ step').D) (A × (Rt W₀ m₀ step').D) ℂ) (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ∑' a, ENNReal.ofReal (((Rt W₀ m₀ step').run₂ .instruments x).branch a ρ).trace.re *
        W.indicator 1 a ≤
      ∑' a, potential (hwProjector B) (((Rt W₀ m₀ step').run₂ .instruments x).branch a ρ) +
        ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp₂.inductionOn generalizing L with
  | pure A a =>
    classical
    rw [run₂_pure, tsum_eq_single a fun a' ha' ↦ by
      rw [SubInstrument.branch_pure_of_ne ha', LinearMap.zero_apply, Matrix.trace_zero,
        Complex.zero_re, ENNReal.ofReal_zero, zero_mul]]
    by_cases ha : a ∈ W
    · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
      obtain ⟨hh, hk, hk', hB⟩ := (hx : LeafGood B Inv W lh lk lk' L a) ha
      refine le_trans ?_ (add_le_add (le_tsum (fun a' ↦ potential (hwProjector B) _) a) le_rfl)
      rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
      exact leaf_le B Inv L hh hk hk' hB hρ hs
    · rw [Set.indicator_of_notMem ha, mul_zero]
      exact zero_le
  | primBind A Bq o k ih =>
    rw [run₂_primBind]
    set p := (LocalSig.Interp.instruments o).frame (Rt W₀ m₀ step').D with hp
    have hpsd : ∀ b, (p.branch b ρ).PosSemidef := fun b ↦ p.posSemidef_branch_apply b hρ
    have hsum : ∀ a, Summable fun b ↦ ((Rt W₀ m₀ step').run₂ .instruments (k b)).branch a (p.branch b ρ) :=
      fun a ↦ (p.isCPTNIFamily.comp_eval (fun b ↦ ((Rt W₀ m₀ step').run₂ .instruments (k b)).isCPTNIFamily)
        a).summable_apply ρ
    have hpos : ∀ a b, (((Rt W₀ m₀ step').run₂ .instruments (k b)).branch a (p.branch b ρ)).PosSemidef :=
      fun a b ↦ ((Rt W₀ m₀ step').run₂ .instruments (k b)).posSemidef_branch_apply a (hpsd b)
    have hsupp : ∀ b, QuerySupportedOn (fun m : _ × HwReg X Z M ↦ m.2)
        {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ Inv s.2}
        (MatrixMap.conj ((1 : Matrix _ _ ℂ) ⊗ₖ compressReg X Z M) (p.branch b ρ)) := fun b ↦ by
      have h := DSubInstrument.Intertwines.frame_amplifyLeft (LocalSig.Interp.instruments o)
        (R := (Rt W₀ m₀ step').D) (S := (Rt W₀ m₀ step').D) (MatrixMap.conj (compressReg X Z M)) b
      have h' := LinearMap.congr_fun h ρ
      simp only [LinearMap.comp_apply] at h'
      erw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj] at h'
      have hg : QuerySupportedOn (fun m : _ × HwReg X Z M ↦ m.2)
          {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ Inv s.2}
          (p.branch b (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :=
        QuerySupportedOn.amplify_snd (q := id) hs _
      rw [hp]
      erw [← h']
      exact hg
    calc ∑' a, ENNReal.ofReal ((DSubInstrument.bind p fun b ↦ (Rt W₀ m₀ step').run₂ .instruments (k b)).branch
            a ρ).trace.re * W.indicator 1 a
        = ∑' b, ∑' a, ENNReal.ofReal (((Rt W₀ m₀ step').run₂ .instruments (k b)).branch a
            (p.branch b ρ)).trace.re * W.indicator 1 a := by
          simp_rw [DSubInstrument.branch_bind_apply]
          rw [tsum_comm]
          refine tsum_congr fun a ↦ ?_
          rw [Matrix.ofReal_trace_re_tsum (hsum a) (hpos a), ENNReal.tsum_mul_right]
      _ ≤ ∑' b, (∑' a, potential (hwProjector B) (((Rt W₀ m₀ step').run₂ .instruments (k b)).branch a
            (p.branch b ρ)) + ENNReal.ofReal (readError X Z lh lk lk') *
              ENNReal.ofReal (p.branch b ρ).trace.re) :=
          tsum_le_tsum fun b ↦ ih b L (hx b) _ (hpsd b) (hsupp b)
      _ ≤ _ := by
          rw [tsum_add, ENNReal.tsum_mul_left, tsum_comm]
          refine add_le_add (le_of_eq (tsum_congr fun a ↦ ?_))
            (by gcongr; exact p.isCPTNIFamily.tsum_ofReal_trace_re_le hρ)
          rw [DSubInstrument.branch_bind_apply]
          exact (potential_tsum _ (hsum a) (hpos a)).symm
  | queryBind A Bq i E ℓ k ih =>
    rcases i with ((i | c) | c) | j
    · exact (hx : False).elim
    · obtain ⟨hk, hc⟩ := (hx : KeepUpd c ∧ ∀ (r : c.Result) (v : spongeOSpec X Z (query c)),
        out c r = some v → Held (LeafGood B Inv W lh lk lk') (k r) (L ++ [⟨query c, v⟩]))
      rw [run₂_queryBind]
      set p := (Rt W₀ m₀ step').queryStep (.inl (.inl (.inr c))) E ℓ with hp
      have hpsd : ∀ r, (p.branch r ρ).PosSemidef := fun r ↦ p.posSemidef_branch_apply r hρ
      have hsum : ∀ a, Summable fun r ↦ ((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a (p.branch r ρ) :=
        fun a ↦ (p.isCPTNIFamily.comp_eval (fun r ↦ ((Rt W₀ m₀ step').run₂ .instruments (k r)).isCPTNIFamily)
          a).summable_apply ρ
      have hpos : ∀ a r, (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a (p.branch r ρ)).PosSemidef :=
        fun a r ↦ ((Rt W₀ m₀ step').run₂ .instruments (k r)).posSemidef_branch_apply a (hpsd r)
      have hdec : ∀ r : c.Result, QuerySupportedOn (fun m : _ × HwReg X Z M ↦ m.2)
          {s | s ∈ {s : HwReg X Z M | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧
            Inv s.2} ∧ dbAns (hwView s.2.1 s.1) (query c) = out c r}
          (MatrixMap.conj ((1 : Matrix _ _ ℂ) ⊗ₖ compressReg X Z M) (p.branch r ρ)) := fun r ↦ by
        rw [hp]
        erw [conj_queryStep (Rt W₀ m₀ step') (compressReg X Z M) compressReg_mul_self
          conjTranspose_compressReg]
        exact supp_queryStep (conjReg (Rt W₀ m₀ step') (compressReg X Z M) compressReg_mul_self
          conjTranspose_compressReg)
          {s : HwReg X Z M | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ Inv s.2}
          {s : HwReg X Z M | s ∈ {s : HwReg X Z M | (NoBotDb s.1 ∧
            DbReg.Agrees L (hwView s.2.1 s.1)) ∧ Inv s.2} ∧ dbAns (hwView s.2.1 s.1) (query c) =
              out c r}
          (.inl (.inl (.inr c))) r
          (supp_read_step W₀ m₀ step' c hk r _) E ℓ hs
      have key : ∀ r : c.Result, ∑' a, ENNReal.ofReal (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a
            (p.branch r ρ)).trace.re * W.indicator 1 a ≤
          ∑' a, potential (hwProjector B) (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a (p.branch r ρ)) +
            ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal (p.branch r ρ).trace.re := by
        intro r
        rcases hv : out c r with _ | v
        · -- an empty outcome has weight zero on registers with no empty decompressed cell
          have h0 : p.branch r ρ = 0 := by
            refine eq_zero_of_conj_eq_zero ?_
            ext m m'
            by_contra hne
            obtain ⟨⟨⟨⟨hnb, -⟩, -⟩, hcell⟩, -⟩ := hdec r m m' hne
            have := isSome_dbAns_hwView hnb (query c)
            rw [hcell, hv] at this
            exact absurd this (by simp)
          refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun a ↦ ?_) zero_le
          erw [h0, map_zero, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, zero_mul]
        · refine ih r (L ++ [⟨query c, v⟩]) (by exact hc r v hv) _ (hpsd r) ((hdec r).mono ?_)
          rintro s ⟨⟨⟨hnb, hag⟩, hinv⟩, hcell⟩
          refine ⟨⟨hnb, fun e he ↦ ?_⟩, hinv⟩
          rcases List.mem_append.mp he with he | he
          · exact hag e he
          · rw [List.mem_singleton.mp he]
            exact hcell.trans hv
      calc ∑' a, ENNReal.ofReal ((DSubInstrument.bind p fun r ↦ (Rt W₀ m₀ step').run₂ .instruments (k r)).branch
              a ρ).trace.re * W.indicator 1 a
          = ∑' r, ∑' a, ENNReal.ofReal (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a
              (p.branch r ρ)).trace.re * W.indicator 1 a := by
            simp_rw [DSubInstrument.branch_bind_apply]
            rw [tsum_comm]
            refine tsum_congr fun a ↦ ?_
            rw [Matrix.ofReal_trace_re_tsum (hsum a) (hpos a), ENNReal.tsum_mul_right]
        _ ≤ ∑' r, (∑' a, potential (hwProjector B) (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a
              (p.branch r ρ)) + ENNReal.ofReal (readError X Z lh lk lk') *
                ENNReal.ofReal (p.branch r ρ).trace.re) :=
            tsum_le_tsum key
        _ ≤ _ := by
            rw [tsum_add, ENNReal.tsum_mul_left, tsum_comm]
            refine add_le_add (le_of_eq (tsum_congr fun a ↦ ?_))
              (by gcongr; exact p.isCPTNIFamily.tsum_ofReal_trace_re_le hρ)
            rw [DSubInstrument.branch_bind_apply]
            exact (potential_tsum _ (hsum a) (hpos a)).symm
    · exact (hx : False).elim
    · exact (hx : False).elim

/-- **The leaf of a projected game**: the outcome measure of the winning values is at most the
event weight of `B` plus `readError` times the trace. -/
theorem outcomeMeasure_le_eventWeight [MeasurableSpace α] (B : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (Inv : Hw X Z × M → Prop) {W : Set α} (hW : MeasurableSet W)
    (lh lk lk' : ℕ) {A : QReg} (x : QComp ((hwSpec X Z M).sum T) A Bq α)
    (hx : Held (LeafGood B Inv W lh lk lk') x [])
    (ρ : SubState (A × (Rt W₀ m₀ step').D))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | NoBotDb s.1 ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ.matrix)) :
    ((Rt W₀ m₀ step').run₂ .instruments x).outcomeMeasure ρ W ≤
      (Rt W₀ m₀ step').eventWeight .instruments (hwProjector B) x ρ.matrix +
        ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.matrix.trace.re := by
  have heq := (eventWeight_eq_tsum_potential (Rt W₀ m₀ step') LocalSig.Interp.instruments
    (hwProjector B) x ρ.matrix).trans ((QuantumComp₂.leafEquiv Bq α).tsum_eq
      (fun p ↦ potential (hwProjector B)
        (((Rt W₀ m₀ step').run .instruments x).branch p ρ.matrix))).symm
  rw [DSubInstrument.outcomeMeasure_apply _ _ hW, heq]
  exact tsum_indicator_le W₀ m₀ step' B Inv W lh lk lk' x [] hx ρ.matrix ρ.posSemidef
    (hs.mono fun s h ↦ ⟨⟨h.1, fun e he ↦ absurd he List.not_mem_nil⟩, h.2⟩)

end held

end leanSphincs.QuantumGame.Qrpm.Judge
