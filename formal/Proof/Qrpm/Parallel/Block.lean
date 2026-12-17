module

public import Proof.Quantum.Parallel.Backward
public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open IPFunctor StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime
open scoped ENNReal

variable {spec : QuantumOracleSpec.{0,0}} (R : QuantumRuntime spec)
  (B : Matrix R.D R.D ℂ) (g : R.D → ℕ) (disabled : spec.Port → ℕ)
  (P C : ℕ) (r : ℝ≥0∞)

/-- A direct vector port consumes `P` cells of grade but only one layer of amplitude. -/
def LayerRule : Prop :=
  ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (ρ : SubState (A × R.D)) (n : ℕ), disabled i = 0 → n + P ≤ C →
    QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) ρ.matrix →
    let d := R.queryStep i E e
    (∀ b, QuerySupportedOn (fun a ↦ g a.2) (Set.Iic (n+P)) (d.post ρ b).matrix) ∧
    (∑' b, potential B (d.post ρ b).matrix) ^ (2⁻¹ : ℝ) ≤
      potential B ρ.matrix ^ (2⁻¹ : ℝ) + (r * wt ρ) ^ (2⁻¹ : ℝ)

/-- The intermediate local operations may have arbitrary classical outcomes. Their
branches must be recombined before charging the next layer. -/
theorem block_bound (hs : LayerRule R B g disabled P C r)
    {A J : QReg} (x : QComp spec A J Unit) (ρ : SubState (A × R.D)) {n k : ℕ}
    (h0 : IFreeM.IsChargeBound x (portCharge disabled) 0)
    (hk : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) k)
    (hn : n + k * P ≤ C)
    (hg : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) ρ.matrix) :
    potential B (((R.run₂ .instruments x).post ρ ()).matrix) ^ (2⁻¹ : ℝ) ≤
      reserve (potential B ρ.matrix) (r * wt ρ) (wt ρ) k 0 := by
  induction x using QuantumComp₂.inductionOn generalizing n k with
  | pure A a =>
    cases a
    erw [run₂_pure, DSubInstrument.matrix_post, SubInstrument.branch_pure_self]
    exact le_self_add.trans le_self_add
  | primBind A J o t ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h0 hk
    let d := (LocalSig.Interp.instruments o).frame R.D
    have hb (b) := ih b (d.post ρ b) (n := n) (k := k) (h0.2 (ULift.up b))
      (hk.2 (ULift.up b)) hn (by
        rw [DSubInstrument.matrix_post]
        erw [DSubInstrument.branch_frame_apply]
        exact hg.amplify_snd (q := g) _)
    have he : potential B (((R.run₂ .instruments (QuantumComp₂.primBind o t)).post ρ ()).matrix) =
        ∑' b, potential B (((R.run₂ .instruments (t b)).post (d.post ρ b) ()).matrix) := by
      erw [run₂_primBind, DSubInstrument.matrix_post, DSubInstrument.branch_bind_apply]
      exact potential_tsum B ((d.isCPTNIFamily.comp_eval
        (fun b ↦ (R.run₂ .instruments (t b)).isCPTNIFamily) ()).summable_apply ρ.matrix)
        fun b ↦ (R.run₂ .instruments (t b)).posSemidef_branch_apply () (d.post ρ b).posSemidef
    rw [he]
    exact (reserve_branches d ρ r hb).trans (reserve_mono
      (tsum_potential_frame_le B (LocalSig.Interp.instruments o) ρ.posSemidef)
      le_rfl le_rfl le_rfl le_rfl)
  | queryBind A J i E e t ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h0 hk
    let d := R.queryStep i E e
    have hk1 : 1 ≤ k := hk.1
    have heq : (k-1).succ = k := Nat.sub_add_cancel hk1
    have hnext : n + P + (k-1)*P ≤ C := by
      rw [add_assoc, add_comm P, ← Nat.succ_mul, heq]
      exact hn
    obtain ⟨hpost,hstep⟩ := hs i E e ρ n (Nat.eq_zero_of_le_zero h0.1)
      ((Nat.le_add_right ..).trans hnext) hg
    have hb (b) := ih b (d.post ρ b) (n := n + P) (k := k-1)
      (by have hz := h0.2 (ULift.up b); rw [Nat.zero_sub] at hz; exact hz)
      (hk.2 (ULift.up b)) hnext (hpost b)
    have he : potential B (((R.run₂ .instruments (QuantumComp₂.queryBind i E e t)).post ρ ()).matrix) =
        ∑' b, potential B (((R.run₂ .instruments (t b)).post (d.post ρ b) ()).matrix) := by
      erw [run₂_queryBind, DSubInstrument.matrix_post, DSubInstrument.branch_bind_apply]
      exact potential_tsum B ((d.isCPTNIFamily.comp_eval
        (fun b ↦ (R.run₂ .instruments (t b)).isCPTNIFamily) ()).summable_apply ρ.matrix)
        fun b ↦ (R.run₂ .instruments (t b)).posSemidef_branch_apply () (d.post ρ b).posSemidef
    rw [he]
    refine (reserve_branches d ρ r hb).trans ((reserve_spend _ _ hstep).trans_eq ?_)
    rw [← Nat.cast_succ, heq]

end leanSphincs.QuantumGame.Parallel.Qrpm
