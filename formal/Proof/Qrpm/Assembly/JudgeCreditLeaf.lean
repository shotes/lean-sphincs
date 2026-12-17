module

public import Proof.Qrom.Assembly.JudgeLeaf
public import Proof.Quantum.StaticWave.Project

@[expose] public section

/-!
# Judge leaves projected off a contact set

`JudgeLeaf.outcomeMeasure_le_eventWeightD` for the winning leaves projected off an arbitrary set
`C` of final registers: if every register of the invariant whose view holds the log is in `B ∪ C`,
the winning leaves off `C` weigh at most the event weight of `B` plus the read error. `C` is not
charged.
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCredit

open Matrix IPFunctor OracleSpec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid Qrpm.Judge Qrom.Assembly.JudgeLeaf
open scoped Kronecker ComplexOrder ENNReal Classical

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {T : QuantumOracleSpec.{0, 0}} {Bq : QReg} {α : Type}
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

theorem potential_zero' {A D Y : Type} [Fintype A] [DecidableEq A] [Fintype D] [Fintype Y]
    (K : Matrix Y D ℂ) : potential K (0 : Matrix (A × D) (A × D) ℂ) = 0 := by
  simp [potential]

/-- **A held leaf off `C`.** -/
theorem leaf_off_le {A : Type} [Fintype A] [DecidableEq A] (B C : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (Inv : Hw X Z × M → Prop) (log : QueryLog (spongeOSpec X Z))
    {lh lk lk' : ℕ} (hh : readCount .h log ≤ lh) (hk : readCount .k log ≤ lk)
    (hk' : readCount .k' log ≤ lk')
    (hB : ∀ s : HwReg X Z M, Inv s.2 → DbReg.Agrees log (hwView s.2.1 s.1) → s ∈ B ∪ C)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | (NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1)) ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    potential (hwProjector Cᶜ) ρ ≤ potential (hwProjector B) ρ +
      ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.trace.re := by
  set C1 := (1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M with hC1
  have hCh : C1ᴴ = C1 := by
    rw [hC1, conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressReg]
  have hCC : C1 * C1 = 1 := by
    rw [hC1, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  have hrec := readsRecorded log hh hk hk' hρ (hs.mono fun s h ↦ h.1)
  have hρC : ρ = MatrixMap.conj C1 (MatrixMap.conj C1 ρ) := by
    rw [MatrixMap.conj_apply, MatrixMap.conj_apply, hCh, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hCC, Matrix.one_mul, Matrix.mul_assoc, hCC, Matrix.mul_one]
  have hInv : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2.2) {p | Inv p} ρ := by
    rw [hρC]
    refine QuerySupportedOn.conj hs fun a b hK hb ↦ ?_
    show Inv a.2.2
    rw [one_kron_compressReg_ne_zero hK]
    exact hb.2
  have hagree : (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * ρ).trace.re =
      ∑ x, if DbReg.Agrees log (hwView x.2.2.1 x.2.1) then (ρ x x).re else 0 := by
    rw [agreeReg, one_kron_diagonal_snd]
    simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have htr : ρ.trace.re = ∑ x, (ρ x x).re := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum]
  have hpt : ∀ x : A × HwReg X Z M, (if x.2 ∈ Cᶜ then (ρ x x).re else 0) ≤
      (if x.2 ∈ B then (ρ x x).re else 0) +
        ((ρ x x).re - if DbReg.Agrees log (hwView x.2.2.1 x.2.1) then (ρ x x).re else 0) := by
    intro x
    have hnn : 0 ≤ (ρ x x).re := (Complex.le_def.mp (hρ.diag_nonneg (i := x))).1
    by_cases h0 : ρ x x = 0
    · simp [h0]
    · have hI : Inv x.2.2 := (hInv x x h0).1
      by_cases hag : DbReg.Agrees log (hwView x.2.2.1 x.2.1)
      · by_cases hC : x.2 ∈ Cᶜ
        · have hb : x.2 ∈ B := (hB x.2 hI hag).resolve_right hC
          simp only [hC, hb, hag, ite_true, sub_self, add_zero, le_refl]
        · simp only [hC, hag, ite_false, ite_true, sub_self, add_zero]
          split_ifs <;> linarith
      · simp only [hag, ite_false, sub_zero]
        split_ifs <;> linarith
  rw [potential_hwProjector_eq, potential_hwProjector_eq]
  have he : 0 ≤ readError X Z lh lk lk' := by
    unfold readError
    positivity
  have ht : 0 ≤ ρ.trace.re := hρ.trace_re_nonneg
  rw [← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (Finset.sum_nonneg fun x _ ↦ by
    split_ifs
    · exact (Complex.le_def.mp (hρ.diag_nonneg (i := x))).1
    · exact le_rfl) (mul_nonneg he ht)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← htr, ← hagree] at hsum
  nlinarith [hrec, hsum]

variable (W₀ : Hw X Z) (m₀ : M)
  (step' : ∀ j : T.Port, SubInstrument (T.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
    (T.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (T.Result j))

/-- **The held reads off `C`, summed over the winning values.** -/
theorem tsum_off_le (B C : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (Inv : Hw X Z × M → Prop) (I : HwReg X Z M → Prop) (W : Set α) (lh lk lk' : ℕ) {A : QReg}
    (x : QComp ((hwSpec X Z M).sum T) A Bq α) (L : QueryLog (spongeOSpec X Z))
    (hx : Held (LeafGoodD (B ∪ C) Inv I W lh lk lk') x L)
    (ρ : Matrix (A × (Rt W₀ m₀ step').D) (A × (Rt W₀ m₀ step').D) ℂ) (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ∑' a, potential (hwProjector Cᶜ) (((Rt W₀ m₀ step').run₂ .instruments x).branch a ρ) *
        W.indicator 1 a ≤
      ∑' a, potential (hwProjector B) (((Rt W₀ m₀ step').run₂ .instruments x).branch a ρ) +
        ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp₂.inductionOn generalizing L with
  | pure A a =>
    classical
    rw [run₂_pure, tsum_eq_single a fun a' ha' ↦ by
      rw [SubInstrument.branch_pure_of_ne ha', LinearMap.zero_apply]
      erw [potential_zero']
      rw [zero_mul]]
    by_cases ha : a ∈ W
    · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
      obtain ⟨hh, hk, hk', hB⟩ := (hx : LeafGoodD (B ∪ C) Inv I W lh lk lk' L a) ha
      refine le_trans ?_ (add_le_add (le_tsum (fun a' ↦ potential (hwProjector B) _) a) le_rfl)
      rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
      by_cases h0 : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ = 0
      · have hz : ρ = 0 := eq_zero_of_conj_eq_zero h0
        subst hz
        erw [potential_zero']
        exact zero_le
      · obtain ⟨m, m', hm⟩ : ∃ m m',
            MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ m m' ≠ 0 := by
          by_contra hn
          exact h0 (Matrix.ext fun m m' ↦ not_not.mp fun h ↦ hn ⟨m, m', h⟩)
        obtain ⟨⟨hnb, hag⟩, -, hI⟩ := (hs m m' hm).1
        exact leaf_off_le B C Inv L hh hk hk' (hB ⟨m.2, hI, hnb, hag⟩) hρ
          (hs.mono fun s h ↦ ⟨h.1, h.2.1⟩)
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
        {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)}
        (MatrixMap.conj ((1 : Matrix _ _ ℂ) ⊗ₖ compressReg X Z M) (p.branch b ρ)) := fun b ↦ by
      have h := DSubInstrument.Intertwines.frame_amplifyLeft (LocalSig.Interp.instruments o)
        (R := (Rt W₀ m₀ step').D) (S := (Rt W₀ m₀ step').D) (MatrixMap.conj (compressReg X Z M)) b
      have h' := LinearMap.congr_fun h ρ
      simp only [LinearMap.comp_apply] at h'
      erw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj] at h'
      have hg : QuerySupportedOn (fun m : _ × HwReg X Z M ↦ m.2)
          {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)}
          (p.branch b (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :=
        QuerySupportedOn.amplify_snd (q := id) hs _
      rw [hp]
      erw [← h']
      exact hg
    calc ∑' a, potential (hwProjector Cᶜ) ((DSubInstrument.bind p fun b ↦ (Rt W₀ m₀ step').run₂ .instruments (k b)).branch
            a ρ) * W.indicator 1 a
        = ∑' b, ∑' a, potential (hwProjector Cᶜ) (((Rt W₀ m₀ step').run₂ .instruments (k b)).branch a
            (p.branch b ρ)) * W.indicator 1 a := by
          simp_rw [DSubInstrument.branch_bind_apply]
          rw [tsum_comm]
          refine tsum_congr fun a ↦ ?_
          erw [potential_tsum _ (hsum a) (hpos a)]; exact ENNReal.tsum_mul_right.symm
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
        out c r = some v → Held (LeafGoodD (B ∪ C) Inv I W lh lk lk') (k r) (L ++ [⟨query c, v⟩]))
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
            (Inv s.2 ∧ I s)} ∧ dbAns (hwView s.2.1 s.1) (query c) = out c r}
          (MatrixMap.conj ((1 : Matrix _ _ ℂ) ⊗ₖ compressReg X Z M) (p.branch r ρ)) := fun r ↦ by
        rw [hp]
        erw [conj_queryStep (Rt W₀ m₀ step') (compressReg X Z M) compressReg_mul_self
          conjTranspose_compressReg]
        exact supp_queryStep (conjReg (Rt W₀ m₀ step') (compressReg X Z M) compressReg_mul_self
          conjTranspose_compressReg)
          {s : HwReg X Z M | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)}
          {s : HwReg X Z M | s ∈ {s : HwReg X Z M | (NoBotDb s.1 ∧
            DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)} ∧ dbAns (hwView s.2.1 s.1) (query c) =
              out c r}
          (.inl (.inl (.inr c))) r
          (supp_read_step W₀ m₀ step' c hk r _) E ℓ hs
      have key : ∀ r : c.Result, ∑' a, potential (hwProjector Cᶜ) (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a
            (p.branch r ρ)) * W.indicator 1 a ≤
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
          erw [h0, map_zero, potential_zero', zero_mul]
        · refine ih r (L ++ [⟨query c, v⟩]) (by exact hc r v hv) _ (hpsd r) ((hdec r).mono ?_)
          rintro s ⟨⟨⟨hnb, hag⟩, hinv⟩, hcell⟩
          refine ⟨⟨hnb, fun e he ↦ ?_⟩, hinv⟩
          rcases List.mem_append.mp he with he | he
          · exact hag e he
          · rw [List.mem_singleton.mp he]
            exact hcell.trans hv
      calc ∑' a, potential (hwProjector Cᶜ) ((DSubInstrument.bind p fun r ↦ (Rt W₀ m₀ step').run₂ .instruments (k r)).branch
              a ρ) * W.indicator 1 a
          = ∑' r, ∑' a, potential (hwProjector Cᶜ) (((Rt W₀ m₀ step').run₂ .instruments (k r)).branch a
              (p.branch r ρ)) * W.indicator 1 a := by
            simp_rw [DSubInstrument.branch_bind_apply]
            rw [tsum_comm]
            refine tsum_congr fun a ↦ ?_
            erw [potential_tsum _ (hsum a) (hpos a)]; exact ENNReal.tsum_mul_right.symm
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

/-- The weight of a substate projected off `C` is the potential of `Cᶜ`. -/
theorem wt_retain_off {A : QReg} (C : Set (HwReg X Z M)) (σ : SubState (A × HwReg X Z M)) :
    StaticWave.Cut.wt (StaticWave.Cut.retain {x | x.2 ∉ C} σ) =
      potential (hwProjector Cᶜ) σ.matrix := by
  rw [potential_hwProjector_eq]
  simp only [StaticWave.Cut.wt, StaticWave.Cut.retain, MatrixMap.trace_conj_apply,
    conjTranspose_setProj, setProj_mul_self]
  congr 1
  simp only [setProj, Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum, Set.indicator,
    Set.mem_compl_iff, Pi.one_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x.2 ∈ C <;> simp [h]

/-- **The winning leaves off `C`** weigh at most the event weight of `B` plus the read error. -/
theorem tsum_retain_le (B C : Set (HwReg X Z M)) [DecidablePred (· ∈ B)] (Inv : Hw X Z × M → Prop)
    (I : HwReg X Z M → Prop) (W : Set α) (lh lk lk' : ℕ) {A : QReg}
    (x : QComp ((hwSpec X Z M).sum T) A Bq α)
    (hx : Held (LeafGoodD (B ∪ C) Inv I W lh lk lk') x [])
    (ρ : SubState (A × (Rt W₀ m₀ step').D))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ.matrix)) :
    ∑' r, StaticWave.Cut.wt (StaticWave.Cut.retain {x | x.2 ∉ C}
        (((Rt W₀ m₀ step').run₂ .instruments x).post ρ r)) * W.indicator 1 r ≤
      (Rt W₀ m₀ step').eventWeight .instruments (hwProjector B) x ρ.matrix +
        ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.matrix.trace.re := by
  have heq := (eventWeight_eq_tsum_potential (Rt W₀ m₀ step') LocalSig.Interp.instruments
    (hwProjector B) x ρ.matrix).trans ((QuantumComp₂.leafEquiv Bq α).tsum_eq
      (fun p ↦ potential (hwProjector B)
        (((Rt W₀ m₀ step').run .instruments x).branch p ρ.matrix))).symm
  have hl : ∀ r, StaticWave.Cut.wt (StaticWave.Cut.retain {x | x.2 ∉ C}
      (((Rt W₀ m₀ step').run₂ .instruments x).post ρ r)) * W.indicator 1 r =
      potential (hwProjector Cᶜ) (((Rt W₀ m₀ step').run₂ .instruments x).branch r ρ.matrix) *
        W.indicator 1 r := fun r ↦ congrArg (· * W.indicator 1 r) (wt_retain_off C _)
  rw [tsum_congr hl, heq]
  exact tsum_off_le W₀ m₀ step' B C Inv I W lh lk lk' x [] hx ρ.matrix ρ.posSemidef
    (hs.mono fun s h ↦ ⟨⟨h.1, fun e he ↦ absurd he List.not_mem_nil⟩, h.2⟩)

end leanSphincs.QuantumGame.Qrpm.JudgeCredit
