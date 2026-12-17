module

public import Proof.Qrpm.Parallel.MacroCount
public import Proof.Qrpm.Parallel.MacroStages

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime Round Schedule

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {P : ℕ}
  (Q : QuantumRuntime (mixSpec X Z S M P))
  (rd : (i : SpongePort) → Q.D → Addr X Z i → Round.Resp X Z i)
  (hQ : ∀ c, (Q.step (.inr c)).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead rd c))))
  (m : ∀ i, (mixSpec X Z S M P).In i × Q.D → ℕ)
  (mp : (p : SpongePort) → (Addr X Z p × Round.Resp X Z p) × Q.D → ℕ)
  (hm : ∀ c (a : Lane X Z c × Q.D), m (.inr c) a = ∑ j, mp (c j) ((a.1.1 j, a.1.2 j), a.2))

private theorem gate_count (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (g : Fin 8) :
    DRuns Q m (gateStage S M π d g) (onScr fun _ j ↦ gate X Z π (d j) g) 0 :=
  (DRuns.relabel (R := Q) (m := m) (A := Work X Z d) (B := Work X Z d)
    ((Equiv.piCongrRight fun j ↦ gate X Z π (d j) g).prodCongr (Equiv.refl _))).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem add_count (d : Fin P → Bool) :
    DRuns Q m (addStage S M d) (fun q ↦ ((q.1.1, fun j ↦ addE (d j) (q.1.1 j) (q.1.2 j)), q.2)) 0 :=
  (DRuns.relabel (R := Q) (m := m) (A := Work X Z d) (B := Work X Z d)
    (Equiv.prodShear (Equiv.refl _) fun σ ↦ Equiv.piCongrRight fun j ↦ addE (d j) (σ j))).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)

include hQ hm in
private theorem vec_count (d : Fin P → Bool) (c : Fin P → SpongePort) :
    DRuns Q m (vecCall S M d c) (onScr fun t j ↦ laneRound rd (c j) t)
      (fun a ↦ ∑ j, mp (c j) (view X Z (c j) (a.1.1 j), a.2)) := by
  let E := QReg.of (reg P (rpmReg (X × Z)) d)
  let e : Work X Z d ≃ (mixSpec X Z S M P).In (.inr c) × E :=
    (laneView X Z c).prodCongr (Equiv.refl _)
  have h := DRuns.query (R := Q) (m := m) (.inr c) E e
    (runsAs_layerQuery Q c _ (hQ c) E e)
    ((queryEquivOut _ Q.D E).injective.comp
      (((tableOracleEquiv (layerRead rd c)).injective.prodMap Function.injective_id).comp
        (queryEquivIn e Q.D).injective))
  refine (h.bind' (DRuns.relabel (A := QReg.of ((mixSpec X Z S M P).Out (.inr c) × E))
    (B := Work X Z d) ((laneView X Z c).symm.prodCongr (Equiv.refl _)))).congr (fun _ ↦ rfl) ?_
  intro a
  exact (Nat.add_zero _).trans (hm c ((laneView X Z c) a.1.1, a.2))

private theorem six_sum {J : Type} [Fintype J] (f : J → Fin 6 → ℕ) :
    (∑ j, f j 0) + ((∑ j, f j 1) + ((∑ j, f j 2) + ((∑ j, f j 3) +
      ((∑ j, f j 4) + ∑ j, f j 5)))) = ∑ j, ∑ i, f j i := by
  rw [Finset.sum_comm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

include hQ hm in
/-- In the layer-major schedule each call sees the corresponding input of every lane.
The controlled database basis is unchanged between sublayers. -/
theorem layerCore_cnt (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    DRuns Q m (layerCore S M π d) (fun q ↦ (act P (rpmAct (phiOf rd π q.2)) d q.1, q.2))
      (fun q ↦ ∑ j, laneCnt rd π mp (d j) (inOf (d j) (q.1 j)).1 q.2) := by
  have hg := gate_count Q m π d
  have hv := vec_count Q rd hQ m mp hm d
  have hb := DRuns.bind' (DRuns.isoGate (R := Q) (m := m) (A := QReg.of (reg P (rpmReg (X × Z)) d))
    (B := Work X Z d) (copyAll (X := X) (Z := Z) d) (copyAll_injective d))
    (DRuns.bind' (hg 0) (DRuns.bind' (hv (sched d 0)) (DRuns.bind' (hg 1)
    (DRuns.bind' (hv (sched d 1)) (DRuns.bind' (hg 2) (DRuns.bind' (hv (sched d 2))
    (DRuns.bind' (hg 3) (DRuns.bind' (add_count Q m d) (DRuns.bind' (hg 4)
    (DRuns.bind' (hv (sched d 3)) (DRuns.bind' (hg 5) (DRuns.bind' (hv (sched d 4))
    (DRuns.bind' (hg 6) (DRuns.bind' (hv (sched d 5)) (hg 7)))))))))))))))
  refine (hb.bind_coGate (B := reg P (rpmReg (X × Z)) d) (copyAll d) (copyAll_injective d)
    (fun q ↦ (act P (rpmAct (phiOf rd π q.2)) d q.1, q.2)) ?_).congr (fun _ ↦ rfl) ?_
  · rintro ⟨x,t⟩
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) rfl
    · change chain₂ rd π t (d j) (chain₁ rd π t (d j) (inOf (d j) (x j)).1) =
        (inOf (d j) (rpmAct (phiOf rd π t) (d j) (x j))).1
      rw [lane_restore, inOf_rpmAct]
    · exact addE_chain₁ rd π t (d j) (x j)
  · rintro ⟨x,t⟩
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add, add_zero]
    exact six_sum fun j u ↦ mp (schedPort (d j) u)
      (view X Z _ (stages rd π (d j) (inOf (d j) (x j)).1 t u), t)

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
