module

public import Proof.Qrpm.Multi.RequestFactor
public import Proof.Qrpm.Multi.BookLayer

@[expose] public section

/-!
# The final relabelling of a request keeps the joint book

The last step of user `u`'s request is the relabelling `e : D ≃ U × E` of its working register,
framed on the common store, followed by the reply (`tailFₙ`). It is one local instrument with a
single outcome, so the local law of the joint book (`bookₙ_prim`) passes a reserve bound of the
continuation at every valid post-state back to the pre-state.

* `frameOpₙ`, `framePostₙ`: the relabelling as a local operation and the relabelled state.
* `tailFₙ_eq`: `tailFₙ` is the continuation at the relabelled state.
* `tail_frame_leₙ`: **the reserve passes the final relabelling** for every forecast, residual
  map and meter.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.StaticWave
  _root_.leanSphincs.QuantumGame.StaticWave.Cut _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime Private
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) {n : ℕ} (w : @World p.params n)
  (m₀ : Fin n → M) (u : Fin n) {D E : QReg} (e : D ≃ U × E)

/-- The final relabelling of a request as a local operation. -/
noncomputable abbrev frameOpₙ : LocalSig.instruments.{0}.Op D :=
  ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel e⟩

/-- The relabelled state, framed on the common store. -/
noncomputable abbrev framePostₙ (ρ : SubState (D × @Storeₙ p.params M n)) :
    SubState (QReg.of (U × E) × @Storeₙ p.params M n) :=
  ((LocalSig.Interp.instruments (frameOpₙ e)).frame (QReg.of (@Storeₙ p.params M n))).post ρ ()

/-- **`tailFₙ` is the continuation at the relabelled state.** -/
theorem tailFₙ_eq {G : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}
    (hG : ∀ r, Payoff (G r)) (r : Resp) (ρ : SubState (D × @Storeₙ p.params M n)) :
    tailFₙ p w m₀ u e G r ρ = G r (framePostₙ p e ρ) := by
  let _ := p.params
  unfold tailFₙ
  refine (Trial.val_primBind (R := oracleₙ p m₀) (frameOpₙ e)
    (fun _ ↦ QuantumComp₂.pure r) hG ρ).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (frameOpₙ e)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  exact Trial.val_pure (R := oracleₙ p m₀) _ hG _

variable {π : Equiv.Perm (X × Z)} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {F : Hw X Z} {t : SpongeKeys X Z}
  {B : Triple.Registry X Z} {P : ℕ} {Q : Type}
  (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)

/-- **The reserve passes the final relabelling**: a reserve bound of the continuation `G o` at
every valid state of the relabelled register gives the bound of `tailFₙ … G o` at every valid
`ρ`, at the same record, context, meters and capacities. -/
theorem tail_frame_leₙ {G : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}
    (hG : ∀ r, Payoff (G r)) (o : Resp) (c : ℝ≥0∞) (j : Fin n → @Journal p.params) (cl : CtxJ n)
    (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (D × @Storeₙ p.params M n))
    (hv : (bookₙ π p A T y f F t B P Tp res).valid j cl h r cap ρ)
    (hb : ∀ τ : SubState (QReg.of (U × E) × @Storeₙ p.params M n),
      (bookₙ π p A T y f F t B P Tp res).valid j cl h r cap τ →
        G o τ ^ (2⁻¹ : ℝ) ≤ (bookₙ π p A T y f F t B P Tp res).bound c j h r cap τ) :
    tailFₙ p w m₀ u e G o ρ ^ (2⁻¹ : ℝ) ≤
      (bookₙ π p A T y f F t B P Tp res).bound c j h r cap ρ := by
  let _ := p.params
  obtain ⟨hv', hbank⟩ := bookₙ_prim Tp res (frameOpₙ e) j cl h r cap ρ hv
  have hl := (bookₙ π p A T y f F t B P Tp res).local_step c _ hbank
    (f := fun b ↦ G o (((LocalSig.Interp.instruments (frameOpₙ e)).frame
      (QReg.of (StoreJ p n M))).post ρ b)) fun b ↦ hb _ (hv' b)
  let _ : Unique (LocalSig.instruments.Outcome (frameOpₙ e)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hne ↦ (hne (Subsingleton.elim b default)).elim] at hl
  rw [tailFₙ_eq p w m₀ u e hG o ρ]
  exact hl

end leanSphincs.QuantumGame.Multi.Qrpm

end
