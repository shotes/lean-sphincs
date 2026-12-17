module

public import Proof.Quantum.Multi.Reserve
public import Proof.Quantum.Parallel.Forecast
public import Proof.Quantum.Parallel.Fresh

@[expose] public section

/-!
# The forecast-averaged frozen-target layer

One direct layer of width `N` on the hardwired sponge runtime with a record memory of arbitrary
type (for `n` users, tagged coordinates and a vector of selector memories) is one conjugation of
the joint register (`Parallel.layer_matrix`). For each completed disclosure the target of the bank
event is frozen during the whole layer, so the arbitrary-PSD estimate applies per completion; the
estimates mix under the common completion (`tapeBank_layer`).

* `tape_layer`: from a per-target estimate of the joint conjugation to the averaged bank.
* `tape_layer_cellTarget`: for cell-target events (`CellTargetBad`) with fresh bound `ε e` of
  every slice, `√bank(layer ρ) ≤ √bank ρ + √N √(𝔼[6 ε] wt ρ)` with no other hypothesis: no
  distinctness of addresses, no separation of users and no pair term.
-/

namespace leanSphincs.QuantumGame.Multi

open StaticWave.Cut _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Qrom _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

private theorem potential_relabel {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] (K : Matrix D D ℂ)
    (e : A ≃ B) (ρ : SubState (A × D)) :
    potential K (((SubInstrument.relabel e).frame D).post ρ ()).matrix ≤ potential K ρ.matrix := by
  have h := tsum_potential_frame_le K (SubInstrument.relabel e) ρ.posSemidef
  rw [tsum_fintype, Fintype.sum_unique] at h
  exact h

variable {X Z S M V H Q : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [Fintype V]
  [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  {n : ℕ} (T : Tapes n V) (res : (Q → ℕ) → T.Res) (seen : H → Fin n → Multiset V)
  {A : QReg} {N : ℕ} (m₀ : Finset S × M) (i : Fin N → Unit) (E : QReg)
  (e : A ≃ Parallel.reg N (Parallel.wiresOf Z X) i × E) (ρ : SubState (A × Reg X Z S M))

/-- The event family of a target family on the hardwired register. -/
noncomputable def massEv (B : H → (Fin n → Multiset V) → Set (Reg X Z S M)) :
    H → (Fin n → Multiset V) → ∀ {A : QReg}, SubState (A × QReg.of (Reg X Z S M)) → ℝ≥0∞ :=
  fun h d _ ρ ↦ mass (B h d) ρ

/-- The state after one direct layer of width `N` on the hardwired runtime. -/
noncomputable abbrev layerFlow : SubState (QReg.of (Parallel.reg N (Parallel.wiresOf Z X) i × E) ×
    Reg X Z S M) :=
  flow (fun _ : Unit ↦ .h) (runtimeR m₀) (Parallel.callMacro (R := Parallel.wiresOf Z X) i E e) ρ ()

/-- **The averaged layer.** A per-target estimate of the joint conjugation, for every completed
disclosure and every input matrix, gives the forecast-averaged estimate of the bank. -/
theorem tape_layer (B : H → (Fin n → Multiset V) → Set (Reg X Z S M))
    (r : (Fin n → Multiset V) → ℝ≥0∞) (h : H) (cap : Q → ℕ)
    (hg : ∀ (d : Fin n → Multiset V) (σ : SubState (Lane N Z X E × Reg X Z S M)),
      potential (hwProjector (B h d)) (MatrixMap.conj
        (serialOp (P := N) (E := E) ((spongeHardwired X Z (hwEmpty X Z) m₀).U .h) N)
        σ.matrix) ^ (2⁻¹ : ℝ) ≤ potential (hwProjector (B h d)) σ.matrix ^ (2⁻¹ : ℝ) +
          ((N : ℝ≥0∞) * r d * ENNReal.ofReal σ.matrix.trace.re) ^ (2⁻¹ : ℝ)) :
    tapeBank T res seen (massEv B) h cap (layerFlow m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      tapeBank T res seen (massEv B) h cap ρ ^ (2⁻¹ : ℝ) +
        (N : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (tapeRate T res seen r h cap * wt ρ) ^ (2⁻¹ : ℝ) := by
  refine tapeBank_layer T res seen _ (N : ℝ≥0∞) r fun d ↦ ?_
  let O := directOf (fun _ : Unit ↦ .h) (runtimeR (X := X) (Z := Z) m₀)
  have he := Parallel.layer_matrix (Z := Z) (X := X) O i
    ((spongeHardwired X Z (hwEmpty X Z) m₀).U .h)
    (fun _ ↦ spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ .h ()) E e ρ
  let σ := ((SubInstrument.relabel e).frame (Reg X Z S M)).post ρ ()
  have ht : σ.matrix.trace = ρ.matrix.trace := by
    dsimp only [σ]
    rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel,
      SubInstrument.trace_relabel_branch_apply]
  refine (congrArg (fun m ↦ potential (hwProjector (B h d)) m ^ (2⁻¹ : ℝ)) he).trans_le ?_
  refine (hg d σ).trans (add_le_add (ENNReal.rpow_le_rpow
    (potential_relabel (hwProjector (B h d)) e ρ) (by positivity)) ?_)
  rw [ht]
  exact le_rfl

/-- **The frozen cell-target layer, averaged.** For cell-target events whose slices all have fresh
bound `ε d` at the completed disclosure `d`, one layer of width `N` raises the root of the
forecast-averaged bank by at most `√N √(𝔼[6 ε] wt ρ)`. -/
theorem tape_layer_cellTarget
    (tgt : H → (Fin n → Multiset V) → Hw X Z → (Finset S × M) → Z → Set X)
    (ε : (Fin n → Multiset V) → ℝ≥0∞) (hεtop : ∀ d, ε d ≠ ⊤)
    (hε : ∀ h d W m t, FreshBound (slice (CellTargetBad (tgt h d)) W m) t (ε d))
    (h : H) (cap : Q → ℕ) :
    tapeBank T res seen (massEv fun h d ↦ CellTargetBad (tgt h d)) h cap
        (layerFlow m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      tapeBank T res seen (massEv fun h d ↦ CellTargetBad (tgt h d)) h cap ρ ^ (2⁻¹ : ℝ) +
        (N : ℝ≥0∞) ^ (2⁻¹ : ℝ) *
          (tapeRate T res seen (fun d ↦ 6 * ε d) h cap * wt ρ) ^ (2⁻¹ : ℝ) :=
  tape_layer T res seen m₀ i E e ρ (fun h d ↦ CellTargetBad (tgt h d)) (fun d ↦ 6 * ε d) h cap
    fun d σ ↦ rpow_inv_two_potential_serialOp_cellTargetBad_le (P := N) (E := E) (tgt h d)
      (hεtop d) (hε h d) (hwEmpty _ _) m₀ σ.posSemidef


/-! ## The layer rule of a forecast-averaged book -/

/-- Each direct layer of the hardwired runtime, as the state map of the grouped induction. -/
noncomputable def hwLayer :
    LayerMap (Parallel.reg N (Parallel.wiresOf Z X)) (QReg.of (Reg X Z S M)) :=
  fun b E e ρ ↦ layerFlow m₀ b E e ρ

/-- **The layer rule.** For the forecast-averaged book of a cell-target event, one direct layer
keeps any record and context, does not increase the weight, and moves one unit `√N` of the
coefficient into the bank. Only the preservation of validity is assumed. -/
theorem cellTarget_layer_rule {C : Type}
    (tgt : H → (Fin n → Multiset V) → Hw X Z → (Finset S × M) → Z → Set X)
    (ε : (Fin n → Multiset V) → ℝ≥0∞) (hεtop : ∀ d, ε d ≠ ⊤)
    (hε : ∀ h d W m t, FreshBound (slice (CellTargetBad (tgt h d)) W m) t (ε d))
    (valid : ∀ {A : QReg}, H → C → (Q → ℕ) → SubState (A × QReg.of (Reg X Z S M)) → Prop)
    (verify fixed : ℝ≥0∞)
    (hkeep : ∀ {A : QReg} (b : Fin N → Unit) (E : QReg)
      (e : A ≃ Parallel.reg N (Parallel.wiresOf Z X) b × E) h (cl : C) cap
      (ρ : SubState (A × QReg.of (Reg X Z S M))), valid h cl cap ρ →
        valid h cl cap (hwLayer m₀ b E e ρ))
    {A : QReg} (b : Fin N → Unit) (E : QReg) (e : A ≃ Parallel.reg N (Parallel.wiresOf Z X) b × E)
    (h : H) (cl : C) (cap : Q → ℕ) (ρ : SubState (A × QReg.of (Reg X Z S M)))
    (hv : valid h cl cap ρ) :
    let book := tapeBook T res seen (massEv fun h d ↦ CellTargetBad (tgt h d)) (fun d ↦ 6 * ε d)
      valid verify fixed
    let σ := hwLayer m₀ b E e ρ
    book.valid h cl cap σ ∧ wt σ ≤ wt ρ ∧
      book.bank h cap σ ^ (2⁻¹ : ℝ) ≤ book.bank h cap ρ ^ (2⁻¹ : ℝ) +
        (N : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (book.rate h cap * wt ρ) ^ (2⁻¹ : ℝ) :=
  ⟨hkeep b E e h cl cap ρ hv,
    wt_flow (fun _ : Unit ↦ .h) (runtimeR m₀) (Parallel.callMacro (R := Parallel.wiresOf Z X) b E e)
      ρ (),
    tape_layer_cellTarget T res seen m₀ b E e ρ tgt ε hεtop hε h cap⟩

end leanSphincs.QuantumGame.Multi
