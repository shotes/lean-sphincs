module

public import Proof.Quantum.StaticWave.SectorCut
public import Proof.Quantum.StaticWave.PrefixCut

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Sector

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped Private
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S]
  {M : Type} [Fintype M] [DecidableEq M] (m₀ : Finset S × M) (T : Finset Z)
  (κ : (recHwSpec X Z S M).Port → ℕ) (hk : ∀ i, κ i = 0 → OffSector (Finset S × M) T i)
  (pre : QComp (recHwSpec X Z S M) U U Unit) (hp : IFreeM.IsChargeBound pre (portCharge κ) 0)

noncomputable def start :=
  Cut.after (runtimeR m₀) pre ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init)

include hk hp in
theorem cut_start (i : Option (↥T → X)) :
    (secPartition (Finset S × M) T).cut (A := U) i (start m₀ pre) =
      Cut.after (runtimeR m₀) pre ((secPartition (Finset S × M) T).cut (A := U) i
        ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init)) :=
  (secPartition_preserves_run₂ m₀ T κ hk pre hp i _ ()).symm

include hk hp in
theorem total_start : (secPartition (Finset S × M) T).cut (A := U) none (start m₀ pre) =
    start m₀ pre := by
  rw [cut_start m₀ T κ hk pre hp]
  exact congrArg (Cut.after (runtimeR m₀) pre) (ecut_none_init m₀ T (SubState.basis ()).matrix
    ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init) rfl)

include hk hp in
theorem weight_start (i : ↥T → X) :
    Cut.wt (cut T (extendFn T i) (start m₀ pre)) ≤ (Fintype.card (↥T → X) : ℝ≥0∞)⁻¹ := by
  change Cut.wt ((secPartition (Finset S × M) T).cut (A := U) (some i) (start m₀ pre)) ≤ _
  rw [cut_start m₀ T κ hk pre hp]
  let ρ := (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  let σ := cut T (extendFn T i) ρ
  have h := Cut.sumPost ((runtimeR m₀).run₂ .instruments pre) σ
  rw [tsum_fintype, Fintype.sum_unique] at h
  refine h.trans_eq ?_
  refine (wt_cut_init m₀ T (extendFn T i) (SubState.basis ()).matrix ρ rfl).trans ?_
  rw [SubState.matrix_basis, Matrix.trace_single_eq_same, Complex.one_re, one_mul,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ENNReal.inv_pow]

variable {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good)) {C : QReg} {α β : Type}
  (suffix : α → QComp (recHwSpec X Z S M) U C β) [MeasurableSpace β] (W : Set β)
  (G : ∀ A : QReg, Req → Word → Set (A × (runtimeR (X := X) (Z := Z) m₀).D))

include hk hp in
theorem play_start (hW : MeasurableSet W)
    (hsign : ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) m w, SecInvariant T (G A m w))
    (x : QComp (spec (wires ports X Z)) U U α) (t : Cut.Memo) :
    Cut.pruned ports (runtimeR m₀) v sg suffix W G x t (start m₀ pre) =
      ∑' i, Cut.pruned ports (runtimeR m₀) v sg suffix W G x t (cut T (extendFn T i) (start m₀ pre)) := by
  refine (congrArg (Cut.pruned ports (runtimeR m₀) v sg suffix W G x t)
    (total_start m₀ T κ hk pre hp).symm).trans ?_
  exact Cut.pruned_partition ports (runtimeR m₀) v sg suffix W G _
    (compatible ports v sg suffix m₀ T κ hk G hsign hfinal hG) hW x t (start m₀ pre)

end leanSphincs.QuantumGame.StaticWave.Sector
