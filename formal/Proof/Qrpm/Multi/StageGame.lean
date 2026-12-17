module

public import Proof.Qrpm.Multi.StageWeight
public import Proof.Qrpm.Multi.Residual
public import Proof.Qrpm.Multi.Entry

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm FixedSplit Paths Spec Private StaticWave StaticWave.Triple QuantumBridge
  GraphRuntime.Staged _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ} (π : Equiv.Perm (X × Z))
  (p : Profile) (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X)
  (f : JointKey) (us : Req → Mark M) (m₀ : Fin n → M) (b : Multi.Adversary n P Parallel.Rpm)

theorem prunedWithₙ_bound (w : @World p.params n)
    (G : ∀ D : QReg, Keyed.Key n → Word → Set (D × @Storeₙ p.params M n))
    (ρ : SubState (U × @Storeₙ p.params M n)) : prunedWithₙ π p A w us m₀ b G ρ ≤ Cut.wt ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact (prunedK_payoff id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w)
    Shared.Won G MeasurableSpace.measurableSet_top (userAt π p A w b) (fun _ ↦ none)).le ρ

/-- Both parts of the keyed game use exactly the same sector cuts, with one change of the
clear family before the last cut. Each stage is paid at its unconditional setup weight. -/
noncomputable def gameStages :
    letI := p.params
    Stages (St := SubState (U × Storeₙ M n)) (stageR₁ (mats p A T) y)
      (stageR₂ (mats p A T) y π) (stageR₃ (mats p A T) y π) := by
  let _ := p.params
  let D := mats p A T
  let w := worldOf p T y f
  let J : Set (Storeₙ M n) := contactSetₙ π p A w
  let E := entryAt π p A w m₀
  let V := prunedWithₙ π p A w us m₀ b
  let cr := contactWithₙ π p A w us m₀ b J
  let G := clearAt (M := M) π p A w
  let H := fun a z ↦ clearOffₙ (M := M) π p A w (stageB3 D y π a z)
  let cut := fun (B : Registry X Z) (t : SpongeKeys X Z) ↦
    Sector.ecut (B := U) (secSet3 (JMem n (Coord n) M) B t)
  have ht := decNoBot_entryAt π p A w m₀
  have hG₁ := fun B k u ↦ clearAt_invariant (M := M) (B := B) (cleanK_gRates π p A w D y k u)
  have hG₂ := fun a (ha : good2 π p A T y f a) B k u ↦
    clearAt_invariant (M := M) (B := B) (clean_middle ha k u)
  have hG₃ := fun a z B k u ↦ clearOffₙ_invariant (M := M) (π := π) (p := p) (A := A)
    (w := w) (Bg := stageB3 D y π a z) B k u
  refine {
    entry := E, wt := Cut.wt
    cut1 := fun a ↦ cut (stageB1 D y) (stageTri1 D y a)
    cut2 := fun a z ↦ cut (stageB2 D y π a) (stageTri2 D y π a z)
    cut3 := fun a z c ↦ cut (stageB3 D y π a z) (stageTri3 D y π a z c)
    V₀ := V G, cr₀ := cr G, V₃ := fun a z ↦ V (H a z), cr₃ := fun a z ↦ cr (H a z)
    good1 := good1 π p A T y f, good2 := good2 π p A T y f, good3 := good3 π p A T y f
    ε := 1024 * trialBound n * Stopped.limit p * ((2 : ℝ≥0∞)^160)⁻¹
    V₀_le := prunedWithₙ_bound π p A us m₀ b w G
    V₃_le := fun a z ↦ prunedWithₙ_bound π p A us m₀ b w (H a z)
    entry_le := FixedSplit.wt_le_one E
    split1 := fun hg ↦ (pruned_split_regₙ π p A w us m₀ b _ (off_first hg) G hG₁ E ht).trans
      (stage_sum_one D y (V G) E)
    cr1 := fun hg ↦ ((contact_split_regₙ us m₀ b (off_first hg) J
      (contactSetₙ_invariant (off_first hg) U) G hG₁ E ht).trans (stage_sum_one D y (cr G) E)).ge
    split2 := fun _ a ha ↦ (pruned_split_regₙ π p A w us m₀ b _ (off_second ha) G
      (hG₂ a ha) _ (decNoBot_cut3 _ ht)).trans (stage_sum_two D y π (V G) _ a)
    cr2 := fun _ a ha ↦ ((contact_split_regₙ us m₀ b (off_second ha) J
      (contactSetₙ_invariant (off_second ha) U) G (hG₂ a ha) _ (decNoBot_cut3 _ ht)).trans
      (stage_sum_two D y π (cr G) _ a)).ge
    clear := fun _ _ _ _ hz ↦ charge_caps us m₀ b hz _
    mono := fun _ _ ↦ contact_clearOffₙ_le us m₀ b _ J
    split3 := fun _ a _ z hz ↦ (pruned_split_regₙ π p A w us m₀ b _ (off_third hz)
      (H a z) (hG₃ a z) _ (decNoBot_cut3 _ (decNoBot_cut3 _ ht))).trans
      (stage_sum_three D y π (V (H a z)) _ a z)
    cr3 := fun _ a _ z hz ↦ ((contact_split_regₙ us m₀ b (off_third hz) J
      (contactSetₙ_invariant (off_third hz) U) (H a z) (hG₃ a z) _
      (decNoBot_cut3 _ (decNoBot_cut3 _ ht))).trans (stage_sum_three D y π (cr (H a z)) _ a z)).ge
    wt1 := ?_, wt2 := ?_, wt3 := ?_ }
  · intro h₁ a
    refine (entry_sector_bound m₀ (off_first h₁) (stageTri1 D y a)).trans_eq ?_
    simp only [regWeight, Finset.card_empty, pow_zero, one_mul, mul_one]
  · intro h₁ a h₂ z
    unfold cut
    rw [cut_first_two]
    refine (entry_sector_bound m₀ (off_pair h₁ h₂) _).trans_eq ?_
    simp only [regWeight, Finset.card_empty, pow_zero, one_mul]
  · intro h₁ a h₂ z h₃ c
    unfold cut
    rw [cut_stages]
    exact entry_sector_bound m₀ (off_all h₁ h₂ h₃) _

end leanSphincs.QuantumGame.Multi.Qrpm
