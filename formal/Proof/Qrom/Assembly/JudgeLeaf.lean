module

public import Proof.Qrpm.Assembly.JudgeCore
public import Proof.Qrom.Assembly.JudgeMask

@[expose] public section

/-!
# The judge leaf with a decompressed invariant of the whole register

`Qrpm.Judge.outcomeMeasure_le_eventWeight` with the support invariant extended by an arbitrary
predicate `I` of the whole decompressed register (database cells included: visited pages, static
trial contents). Decompressed reads are masks, so `I` is kept along the run; at a winning leaf
reached with log `L`, the event need only contain the registers of `Inv` whose view holds `L`
when some register of `I` with no empty cell holds `L`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JudgeLeaf

open Matrix IPFunctor OracleSpec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  Qrpm.Judge
open scoped Kronecker ComplexOrder ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {T : QuantumOracleSpec.{0, 0}} {Bq : QReg} {α : Type}
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

/-- The leaf predicate with a decompressed invariant `I` of the whole register. -/
def LeafGoodD (B : Set (HwReg X Z M)) (Inv : Hw X Z × M → Prop) (I : HwReg X Z M → Prop)
    (W : Set α) (lh lk lk' : ℕ) (L : QueryLog (spongeOSpec X Z)) (a : α) : Prop :=
  a ∈ W → readCount .h L ≤ lh ∧ readCount .k L ≤ lk ∧ readCount .k' L ≤ lk' ∧
    ((∃ s₀ : HwReg X Z M, I s₀ ∧ NoBotDb s₀.1 ∧ DbReg.Agrees L (hwView s₀.2.1 s₀.1)) →
      ∀ s : HwReg X Z M, Inv s.2 → DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B)

variable (W₀ : Hw X Z) (m₀ : M)
  (step' : ∀ j : T.Port, SubInstrument (T.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
    (T.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (T.Result j))

/-- **The held reads, summed over the winning values.** -/
theorem tsum_indicator_leD (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (Inv : Hw X Z × M → Prop) (I : HwReg X Z M → Prop) (W : Set α) (lh lk lk' : ℕ) {A : QReg}
    (x : QComp ((hwSpec X Z M).sum T) A Bq α) (L : QueryLog (spongeOSpec X Z))
    (hx : Held (LeafGoodD B Inv I W lh lk lk') x L)
    (ρ : Matrix (A × (Rt W₀ m₀ step').D) (A × (Rt W₀ m₀ step').D) ℂ) (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | (NoBotDb s.1 ∧ DbReg.Agrees L (hwView s.2.1 s.1)) ∧ (Inv s.2 ∧ I s)}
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
      obtain ⟨hh, hk, hk', hB⟩ := (hx : LeafGoodD B Inv I W lh lk lk' L a) ha
      refine le_trans ?_ (add_le_add (le_tsum (fun a' ↦ potential (hwProjector B) _) a) le_rfl)
      rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
      by_cases h0 : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ = 0
      · have hz : ρ = 0 := eq_zero_of_conj_eq_zero h0
        subst hz
        erw [Matrix.trace_zero]
        rw [Complex.zero_re, ENNReal.ofReal_zero]
        exact zero_le
      · obtain ⟨m, m', hm⟩ : ∃ m m',
            MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ m m' ≠ 0 := by
          by_contra hn
          exact h0 (Matrix.ext fun m m' ↦ not_not.mp fun h ↦ hn ⟨m, m', h⟩)
        obtain ⟨⟨hnb, hag⟩, -, hI⟩ := (hs m m' hm).1
        exact leaf_le B Inv L hh hk hk' (hB ⟨m.2, hI, hnb, hag⟩) hρ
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
        out c r = some v → Held (LeafGoodD B Inv I W lh lk lk') (k r) (L ++ [⟨query c, v⟩]))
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
theorem outcomeMeasure_le_eventWeightD [MeasurableSpace α] (B : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (Inv : Hw X Z × M → Prop) (I : HwReg X Z M → Prop) {W : Set α} (hW : MeasurableSet W)
    (lh lk lk' : ℕ) {A : QReg} (x : QComp ((hwSpec X Z M).sum T) A Bq α)
    (hx : Held (LeafGoodD B Inv I W lh lk lk') x [])
    (ρ : SubState (A × (Rt W₀ m₀ step').D))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ.matrix)) :
    ((Rt W₀ m₀ step').run₂ .instruments x).outcomeMeasure ρ W ≤
      (Rt W₀ m₀ step').eventWeight .instruments (hwProjector B) x ρ.matrix +
        ENNReal.ofReal (readError X Z lh lk lk') * ENNReal.ofReal ρ.matrix.trace.re := by
  have heq := (eventWeight_eq_tsum_potential (Rt W₀ m₀ step') LocalSig.Interp.instruments
    (hwProjector B) x ρ.matrix).trans ((QuantumComp₂.leafEquiv Bq α).tsum_eq
      (fun p ↦ potential (hwProjector B)
        (((Rt W₀ m₀ step').run .instruments x).branch p ρ.matrix))).symm
  rw [DSubInstrument.outcomeMeasure_apply _ _ hW, heq]
  exact tsum_indicator_leD W₀ m₀ step' B Inv I W lh lk lk' x [] hx ρ.matrix ρ.posSemidef
    (hs.mono fun s h ↦ ⟨⟨h.1, fun e he ↦ absurd he List.not_mem_nil⟩, h.2⟩)

end leanSphincs.QuantumGame.Qrom.Assembly.JudgeLeaf
