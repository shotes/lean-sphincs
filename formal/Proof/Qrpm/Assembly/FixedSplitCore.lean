module

public import Proof.Quantum.StaticWave.TotalDB
public import Proof.Quantum.StaticWave.Partition
public import Proof.Quantum.StaticWave.PrefixCut

@[expose] public section

/-!
# Registry partitions of the pruned game, stage by stage

For a registry `B` of cells of `h`, `k`, `k'` (`StaticWave.Triple.Registry`), the decompressed
tables on `B` split every substate on which all cells of `B` hold values:

* **The partition** `regPartition B`: `some t` cuts the registry sector of the table `t` on `B`
  (`Triple.SecEvent3 B (extend3 B t)`), `none` the event that every cell of `B` holds a value; the
  weight of `none` is the sum of the sector weights (`wt_ecut_none_eq_tsum3`).
* **No empty decompressed cell** (`TotalDB.DecNoBot`, kept by every run, every cut and the initial
  state): then `none` fixes the substate (`ecut_none_of_decNoBot`).
* **Compatibility with the pruned game** (`compatible3`): signing requests and final suffixes of
  zero charge for a charge vanishing only off `B` (`Triple.OffTriple`), and clear projections of sets
  invariant off `B` (`Triple.Invariant`).
* **One stage** (`pruned_split3`): on a substate without empty decompressed cell, the pruned game is
  the sum over the tables on `B` of the pruned game on the sector cuts. Stages compose: every cut
  keeps `DecNoBot` (`decNoBot_cut3`), so a later stage may use a registry depending on the earlier
  tables.
* **Composed cuts** (`ecut_ecut`, `ecut_after3`): cuts multiply to the cut of the intersection, and
  commute with a zero-charge prefix; **the starting weight** (`wt_ecut_after_le`) of a registry
  sector after a zero-charge prefix from the initial state is at most
  `|X|⁻¹ ^ #B.1 · |Z|⁻¹ ^ #B.2.1 · |Z|⁻¹ ^ #B.2.2`.
-/

open Matrix IPFunctor
open scoped Kronecker ENNReal

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

open StaticWave StaticWave.Triple _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped
  Private

/-! ## Tables on a registry -/

section tables

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]

/-- The tables on a registry. -/
abbrev RegTab (B : Registry X Z) := (↥B.1 → X) × (↥B.2.1 → Z) × (↥B.2.2 → Z)

/-- A table on `B`, extended by `0` off `B`. -/
def extend3 (B : Registry X Z) (t : RegTab B) : (Z → X) × (X → Z) × (X → Z) :=
  (Sector.extendFn B.1 t.1, Sector.extendFn B.2.1 t.2.1, Sector.extendFn B.2.2 t.2.2)

/-- **The partition events**: `some t` the sector of `t`, `none` every cell of `B` holds a value. -/
def partEvent3 (B : Registry X Z) : Option (RegTab B) → DbReg X Z → Prop
  | some t => SecEvent3 B (extend3 B t)
  | none => fun D ↦ (∀ z ∈ B.1, (D.1 z).isSome) ∧ (∀ x ∈ B.2.1, (D.2.1 x).isSome) ∧
      ∀ x ∈ B.2.2, (D.2.2 x).isSome

instance partEvent3.instDecidablePred (B : Registry X Z) (i : Option (RegTab B)) :
    DecidablePred (partEvent3 B i) :=
  match i with
  | some t => inferInstanceAs (DecidablePred (SecEvent3 B (extend3 B t)))
  | none => fun D ↦ inferInstanceAs (Decidable ((∀ z ∈ B.1, (D.1 z).isSome) ∧
      (∀ x ∈ B.2.1, (D.2.1 x).isSome) ∧ ∀ x ∈ B.2.2, (D.2.2 x).isSome))

variable (M : Type) in
/-- The partition sets of the hardwired register. -/
def partSet3 (B : Registry X Z) (i : Option (RegTab B)) : Set (HwReg X Z M) :=
  {s | partEvent3 B i s.1}

instance partSet3.instDecidablePred {M : Type} (B : Registry X Z) (i : Option (RegTab B)) :
    DecidablePred (· ∈ partSet3 M B i) :=
  fun s ↦ inferInstanceAs (Decidable (partEvent3 B i s.1))

theorem partSet3_some {M : Type} (B : Registry X Z) (t : RegTab B) :
    partSet3 M B (some t) = secSet3 M B (extend3 B t) := rfl

/-- Every partition event looks only at the cells of `B`. -/
theorem on_partEvent3 (B : Registry X Z) : ∀ i : Option (RegTab B), On B (partEvent3 B i)
  | some t => on_secEvent3 B (extend3 B t)
  | none => fun D D' h₁ h₂ h₃ ↦ by
      refine and_congr (forall₂_congr fun z hz ↦ by rw [h₁ z hz])
        (and_congr (forall₂_congr fun x hx ↦ by rw [h₂ x hx])
          (forall₂_congr fun x hx ↦ by rw [h₃ x hx]))

/-- The sector of `t` in coordinates. -/
theorem secEvent3_extend_iff (B : Registry X Z) (t : RegTab B) (D : DbReg X Z) :
    SecEvent3 B (extend3 B t) D ↔
      (∀ z (hz : z ∈ B.1), D.1 z = some (t.1 ⟨z, hz⟩)) ∧
      (∀ x (hx : x ∈ B.2.1), D.2.1 x = some (t.2.1 ⟨x, hx⟩)) ∧
      ∀ x (hx : x ∈ B.2.2), D.2.2 x = some (t.2.2 ⟨x, hx⟩) := by
  refine and_congr (forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_)
    (and_congr (forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_)
      (forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_))
  · rw [show (extend3 B t).1 z = t.1 ⟨z, hz⟩ from Sector.extendFn_of_mem t.1 hz]
  · rw [show (extend3 B t).2.1 x = t.2.1 ⟨x, hx⟩ from Sector.extendFn_of_mem t.2.1 hx]
  · rw [show (extend3 B t).2.2 x = t.2.2 ⟨x, hx⟩ from Sector.extendFn_of_mem t.2.2 hx]

/-- **The sectors partition `none`**: on a database of `none`, exactly one sector holds; off it,
none. -/
theorem card_filter_partEvent3 (B : Registry X Z) (D : DbReg X Z) :
    (Finset.univ.filter fun t : RegTab B ↦ partEvent3 B (some t) D).card =
      if partEvent3 B none D then 1 else 0 := by
  split
  · rename_i hD
    obtain ⟨h₁, h₂, h₃⟩ := hD
    let t₀ : RegTab B := (fun z ↦ (D.1 z.1).get (h₁ z.1 z.2),
      fun x ↦ (D.2.1 x.1).get (h₂ x.1 x.2), fun x ↦ (D.2.2 x.1).get (h₃ x.1 x.2))
    rw [Finset.card_eq_one]
    refine ⟨t₀, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun t ht ↦ ?_⟩⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (secEvent3_extend_iff B t₀ D).2
        ⟨fun z hz ↦ (Option.some_get _).symm, fun x hx ↦ (Option.some_get _).symm,
          fun x hx ↦ (Option.some_get _).symm⟩⟩
    · obtain ⟨e₁, e₂, e₃⟩ := (secEvent3_extend_iff B t D).1 (Finset.mem_filter.1 ht).2
      refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
      · exact Option.some_injective _ ((e₁ z.1 z.2).symm.trans (Option.some_get _).symm)
      · exact Option.some_injective _ ((e₂ x.1 x.2).symm.trans (Option.some_get _).symm)
      · exact Option.some_injective _ ((e₃ x.1 x.2).symm.trans (Option.some_get _).symm)
  · rename_i hD
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ht ↦ hD ?_)
    obtain ⟨e₁, e₂, e₃⟩ := (secEvent3_extend_iff B t D).1 ht
    exact ⟨fun z hz ↦ by rw [e₁ z hz]; rfl, fun x hx ↦ by rw [e₂ x hx]; rfl,
      fun x hx ↦ by rw [e₃ x hx]; rfl⟩

end tables

/-! ## The partition -/

section partition

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **The projector on `none` is the sum of the sector projectors.** -/
theorem hwDecProj_none_eq_sum3 (B : Registry X Z) :
    hwDecProj (partSet3 M B none) = ∑ t : RegTab B, hwDecProj (partSet3 M B (some t)) := by
  have hdiag : (diagonal fun s : HwReg X Z M ↦ if s ∈ partSet3 M B none then (1 : ℂ) else 0) =
      ∑ t : RegTab B, diagonal fun s : HwReg X Z M ↦
        if s ∈ partSet3 M B (some t) then (1 : ℂ) else 0 := by
    ext s s'
    rw [Matrix.sum_apply]
    by_cases hss : s = s'
    · subst hss
      simp only [diagonal_apply_eq]
      rw [Finset.sum_boole]
      have h := card_filter_partEvent3 B s.1
      change (if partEvent3 B none s.1 then (1 : ℂ) else 0) =
        ((Finset.univ.filter fun t : RegTab B ↦ partEvent3 B (some t) s.1).card : ℂ)
      rw [h]
      split <;> simp
    · rw [diagonal_apply_ne _ hss]
      exact (Finset.sum_eq_zero fun t _ ↦ diagonal_apply_ne _ hss).symm
  unfold hwDecProj
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **Split**: the weight of `none` is the sum of the sector weights. -/
theorem wt_ecut_none_eq_tsum3 (B : Registry X Z) (ρ : SubState (A × HwReg X Z M)) :
    Cut.wt (Sector.ecut (partSet3 M B none) ρ) =
      ∑' t : RegTab B, Cut.wt (Sector.ecut (partSet3 M B (some t)) ρ) := by
  have hkron : (1 : Matrix A A ℂ) ⊗ₖ (∑ t : RegTab B, hwDecProj (partSet3 M B (some t))) =
      ∑ t : RegTab B, (1 : Matrix A A ℂ) ⊗ₖ hwDecProj (partSet3 M B (some t)) := by
    ext a b
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [tsum_fintype, Sector.wt_ecut_eq, hwDecProj_none_eq_sum3, hkron, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg fun t _ ↦ Sector.trace_re_one_kron_hwDecProj_nonneg _ ρ]
  exact Finset.sum_congr rfl fun t _ ↦ (Sector.wt_ecut_eq _ ρ).symm

variable (M) in
/-- **The registry partition.** -/
noncomputable def regPartition (B : Registry X Z) :
    Cut.Partition (QReg.of (HwReg X Z M)) (RegTab B) where
  cut i ρ := Sector.ecut (partSet3 M B i) ρ
  split ρ := wt_ecut_none_eq_tsum3 B ρ

theorem regPartition_cut (B : Registry X Z) (i : Option (RegTab B)) {C : QReg}
    (ρ : SubState (C × QReg.of (HwReg X Z M))) :
    (regPartition M B).cut i ρ = Sector.ecut (partSet3 M B i) ρ := rfl

/-! ### Cuts -/

/-- **Cuts multiply** to the cut of the intersection. -/
theorem ecut_ecut (E E' E'' : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ E')] [DecidablePred (· ∈ E'')] (hE : ∀ s, s ∈ E'' ↔ s ∈ E ∧ s ∈ E')
    (ρ : SubState (A × HwReg X Z M)) :
    Sector.ecut E (Sector.ecut E' ρ) = Sector.ecut E'' ρ := by
  refine SubState.ext ?_
  rw [Sector.ecut_matrix, Sector.ecut_matrix, Sector.ecut_matrix, TotalDB.conj_conj,
    ← mul_kronecker_mul, Matrix.one_mul, Sector.hwDecProj_mul_hwDecProj E E' E'' hE]

/-- **`none` fixes a substate without empty decompressed cell.** -/
theorem ecut_none_of_decNoBot (B : Registry X Z) {ρ : SubState (A × HwReg X Z M)}
    (hρ : TotalDB.DecNoBot ρ.matrix) : Sector.ecut (partSet3 M B none) ρ = ρ := by
  have hfix := (TotalDB.decNoBot_iff ρ.matrix).1 hρ
  have e : Sector.ecut (TotalDB.noBotSet M) ρ = ρ := SubState.ext hfix
  rw [← e, ecut_ecut (partSet3 M B none) (TotalDB.noBotSet M) (TotalDB.noBotSet M) fun s ↦ ?_]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨fun z _ ↦ h₁ z, fun x _ ↦ h₂ x, fun x _ ↦ h₃ x⟩

/-- Every cut keeps the absence of empty decompressed cells. -/
theorem decNoBot_cut3 (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    {ρ : SubState (A × HwReg X Z M)} (hρ : TotalDB.DecNoBot ρ.matrix) :
    TotalDB.DecNoBot (Sector.ecut E ρ).matrix :=
  TotalDB.decNoBot_ecut E hρ

end partition

/-! ## Compatibility with the pruned game -/

section compat

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (B : Registry X Z)
  (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)

include hκ in
/-- **The registry partition preserves zero-charge runs of `runtimeR`.** -/
theorem regPartition_preserves_run₂ {A C : QReg} {β : Type} (x : QComp (recHwSpec X Z S M) A C β)
    (hx : IFreeM.IsChargeBound x (portCharge κ) 0) :
    (regPartition (Finset S × M) B).preserves (A := A) (B := C)
      ((runtimeR m₀).run₂ .instruments x) :=
  fun i ρ a ↦ preserves_run₂_ecut3 m₀ κ hκ (partSet3 _ B i) (on_partEvent3 B i) (fun _ ↦ Iff.rfl)
    x hx a ρ

/-- **The registry partition preserves calls of `runtimeR` off `B`.** -/
theorem regPartition_preserves_queryStep {i : (recHwSpec X Z S M).Port}
    (hi : OffTriple (Finset S × M) B i) {A : QReg} (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E) :
    (regPartition (Finset S × M) B).preserves (A := A)
      (B := QReg.of ((recHwSpec X Z S M).Out i × E)) ((runtimeR m₀).queryStep i E ℓ) :=
  fun j ρ r ↦ runtimeR_post_ecut3 m₀ (partSet3 _ B j) (on_partEvent3 B j) (fun _ ↦ Iff.rfl) hi E
    ℓ r ρ

variable {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good)) {C : QReg} {α β : Type}
  (suffix : α → QComp (recHwSpec X Z S M) U C β)
  (G : ∀ A : QReg, Req → Word → Set (A × (runtimeR (X := X) (Z := Z) m₀).D))

include hκ in
/-- **The registry partition is compatible with the pruned game.** -/
theorem compatible3
    (hsign : ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) m w, Invariant B (G A m w)) :
    Cut.Compatible ports (runtimeR m₀) v sg suffix G (regPartition (Finset S × M) B) where
  prim o i ρ b := SubState.ext (Sector.frame_branch_conj LocalSig.Interp.instruments o
    (D := QReg.of (HwReg X Z (Finset S × M))) (hwDecProj (partSet3 (Finset S × M) B i)) b ρ.matrix)
  direct i E e :=
    regPartition_preserves_queryStep m₀ B (i := .inl (.inl (.inl (ports i)))) trivial E e
  sign m E e w := regPartition_preserves_run₂ m₀ B κ hκ _ (hsign m E e w)
  clear m w i ρ := retain_ecut3 _ (on_partEvent3 B i) (fun _ ↦ Iff.rfl) (hG _ m w) ρ
  final a := regPartition_preserves_run₂ m₀ B κ hκ _ (hfinal a)

include hκ in
/-- **One stage of the split.** On a substate without empty decompressed cell, the pruned game is
the sum, over the tables on `B`, of the pruned game on the registry sector cuts. -/
theorem pruned_split3 [MeasurableSpace β] (W : Set β) (hW : MeasurableSet W)
    (hsign : ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) m w, Invariant B (G A m w))
    (x : QComp (spec (wires ports X Z)) U U α) (t : Cut.Memo)
    (ρ : SubState (U × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    Cut.pruned ports (runtimeR m₀) v sg suffix W G x t ρ =
      ∑' tab : RegTab B, Cut.pruned ports (runtimeR m₀) v sg suffix W G x t
        (Sector.ecut (secSet3 (Finset S × M) B (extend3 B tab)) ρ) := by
  have h := Cut.pruned_partition ports (runtimeR m₀) v sg suffix W G _
    (compatible3 m₀ B κ hκ ports v sg suffix G hsign hfinal hG) hW x t ρ
  have e : (regPartition (Finset S × M) B).cut none ρ = ρ := ecut_none_of_decNoBot B hρ
  rw [e] at h
  exact h

/-! ### Zero-charge prefixes -/

include hκ in
/-- **A cut commutes with a zero-charge prefix.** -/
theorem ecut_after3 (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)]
    {F : DbReg X Z → Prop} (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1) {A : QReg}
    (pre : QComp (recHwSpec X Z S M) A A Unit) (hp : IFreeM.IsChargeBound pre (portCharge κ) 0)
    (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)) :
    Sector.ecut E (Cut.after (runtimeR m₀) pre ρ) =
      Cut.after (runtimeR m₀) pre (Sector.ecut E ρ) :=
  (preserves_run₂_ecut3 m₀ κ hκ E hF hE pre hp () ρ).symm

/-- A zero-charge prefix from the initial state has no empty decompressed cell. -/
theorem decNoBot_after_init {A : QReg} (pre : QComp (recHwSpec X Z S M) A A Unit)
    (σ : SubState A) :
    TotalDB.DecNoBot (Cut.after (runtimeR m₀) pre (σ.prod (runtimeR (X := X) (Z := Z) m₀).init)).matrix :=
  TotalDB.runtimeR_run₂_post_decNoBot m₀ pre () (TotalDB.decNoBot_init m₀ σ.matrix)

include hκ in
/-- **The starting weight of a registry sector** after a zero-charge prefix from the initial state:
at most `|X|⁻¹ ^ #B.1 · |Z|⁻¹ ^ #B.2.1 · |Z|⁻¹ ^ #B.2.2`. -/
theorem wt_ecut_after_le (t : (Z → X) × (X → Z) × (X → Z))
    (pre : QComp (recHwSpec X Z S M) U U Unit) (hp : IFreeM.IsChargeBound pre (portCharge κ) 0) :
    Cut.wt (Sector.ecut (secSet3 (Finset S × M) B t)
      (Cut.after (runtimeR m₀) pre ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init))) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ B.1.card *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ B.2.1.card * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ B.2.2.card) := by
  rw [ecut_after3 m₀ B κ hκ _ (on_secEvent3 B t) (fun _ ↦ Iff.rfl) pre hp]
  let ρ : SubState (U × (runtimeR (X := X) (Z := Z) m₀).D) :=
    (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  have h := Cut.sumPost ((runtimeR m₀).run₂ .instruments pre) (Sector.ecut (secSet3 (Finset S × M) B t) ρ)
  rw [tsum_fintype, Fintype.sum_unique] at h
  have h2 := wt_ecut_secSet3_init m₀ B t (A := U) (SubState.basis ()).matrix ρ rfl
  refine h.trans_eq (h2.trans ?_)
  rw [SubState.matrix_basis, Matrix.trace_single_eq_same, Complex.one_re, one_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end compat

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
