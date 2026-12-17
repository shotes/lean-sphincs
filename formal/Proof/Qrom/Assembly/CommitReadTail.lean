module

public import Proof.Qrom.Assembly.CommitReadDet
public import Proof.Qrom.Assembly.TrialRequest
public import Proof.Qrom.Assembly.WindowFree

@[expose] public section

/-!
# The signer's tail on a sector-fixed table

The continuation `Trial.tailStage` of a request after its digest scan, on the transcript `tr`:
nothing on exhaustion; on a landed digest the disclosure of the key messages, the WOTS trials, and
on success the installation and the opening.

From an operator satisfying the invariant `SecInv T H` (fixed by the sector of `H` on the honest trial
addresses `T`, none of them hardwired), the run of the tail is **exactly** the run of
`detTailStage`, which performs the same disclosures and reads but continues with the answers of
`H` (`tailStage_branch_eq`, and for the whole request continuation `tailRun_branch_eq`):

* every read of a trial is deterministic; only the memory changes along the trials;
* the continuation is fixed: the selections `allSome (eval answers)` at `H`, then the installation
  of that selection only (no other database change), then the opening;
* its only outcome is `tailAnswer` (`returns_detTailStage`, `returns_detTailRun`): the other
  outcomes have weight zero;
* it moves the erased label exactly as the installation of the selection does
  (`runsE_detTailStage`, `movesE_detTailRun`), for every input operator.

On the actual world (`implements_world`, `trialData`), with a committed digest table, the outcome is
the assembled signature of the stopped selections (`tailAnswer_committed`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Private Stopped StaticWave GraphSigner Deploy Trial QuantumBridge Spec
  Security Security.GraphView Concrete Completeness Qrpm.Core Coordinates _root_.Quantum
  _root_.Quantum.Qrom _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

/-! ## Branches of binds -/

section binds

variable {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R] {γ δ : Type}

theorem bind_branch_congr (x : SubInstrument P Q γ) {k k' : γ → SubInstrument Q R δ}
    (ρ : Matrix P P ℂ) (b : δ) (h : ∀ a, (k a).branch b (x.branch a ρ) = (k' a).branch b (x.branch a ρ)) :
    (x.bind k).branch b ρ = (x.bind k').branch b ρ := by
  erw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
  exact tsum_congr h

theorem bind_branch_congr_left {x x' : SubInstrument P Q γ} (k : γ → SubInstrument Q R δ)
    (ρ : Matrix P P ℂ) (b : δ) (h : ∀ a, x.branch a ρ = x'.branch a ρ) :
    (x.bind k).branch b ρ = (x'.bind k).branch b ρ := by
  erw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
  exact tsum_congr fun a ↦ by rw [h a]

/-- `d` has the single outcome `c`: every other branch is zero. -/
def Returns (c : γ) (d : SubInstrument P Q γ) : Prop :=
  ∀ c', c' ≠ c → d.branch c' = 0

theorem returns_pure (c : γ) : Returns c (SubInstrument.pure c : SubInstrument P P γ) :=
  fun _ h ↦ SubInstrument.branch_pure_of_ne h

theorem Returns.bind_all {x : SubInstrument P Q γ} {k : γ → SubInstrument Q R δ} {c : δ}
    (hk : ∀ a, Returns c (k a)) : Returns c (x.bind k) := fun c' h ↦ LinearMap.ext fun ρ ↦ by
  erw [DSubInstrument.branch_bind_apply]
  rw [LinearMap.zero_apply]
  exact (tsum_congr fun a ↦ by rw [hk a c' h, LinearMap.zero_apply]).trans tsum_zero

theorem Returns.bind {x : SubInstrument P Q γ} {a₀ : γ} (hx : Returns a₀ x)
    {k : γ → SubInstrument Q R δ} {c : δ} (hk : Returns c (k a₀)) : Returns c (x.bind k) :=
  fun c' h ↦ LinearMap.ext fun ρ ↦ by
    erw [DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single a₀ fun a ha ↦ by rw [hx a ha, LinearMap.zero_apply, map_zero],
      hk c' h, LinearMap.zero_apply, LinearMap.zero_apply]

end binds

/-! ## Disclosures on the comparison runtime -/

section next

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M) {B : QReg}
  {γ β : Type}

/-- A disclosure, realized, is one call of the record port, then its continuation at `v`. -/
theorem run_next (f : Fetch D γ) (K : γ → Stage X Z D M good B β) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (f.next K)) =
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr f.need) B
        (recIn (X := X) (Z := Z) f.need B)).bind fun _ ↦
      ((SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B)).frame _).bind fun _ ↦
        (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (K (f.get v))) := by
  have hp : realizeT v (f.next K) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (.inr f.need) B (recIn (X := X) (Z := Z) f.need B)).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out (.inr f.need) × B)) (B := B)
            (SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B))).bind fun _ ↦
              realizeT v (K (f.get v)) := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  erw [run₂_act_bind]

/-- **A disclosure keeps the equality of continuations on the invariant.** -/
theorem next_branch_eq (T : Finset Z) (h : Z → X) (f : Fetch D γ)
    {K K' : γ → Stage X Z D M good B β}
    (hK : ∀ σ, SecInv T h σ → ∀ c,
      ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (K (f.get v)))).branch c σ =
        ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (K' (f.get v)))).branch c σ)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ)
    (hρ : SecInv T h ρ) (c : β) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (f.next K))).branch c ρ =
      ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v (f.next K'))).branch c ρ := by
  rw [run_next, run_next]
  refine bind_branch_congr _ ρ c fun m ↦ bind_branch_congr _ _ c fun u ↦ hK _ ?_ c
  exact keepsI_frame _ u _ (keepsI_record m₀ T h f.need _ m ρ hρ)

/-- The realization of `x` has the single outcome `c`. -/
def ReturnsT (c : β) (x : Stage X Z D M good B β) : Prop :=
  Returns c ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v x))

theorem returnsT_pure (c : β) :
    ReturnsT v m₀ c (QuantumComp₂.pure c : Stage X Z D M good B β) := by
  unfold ReturnsT
  rw [show realizeT v (QuantumComp₂.pure c : Stage X Z D M good B β) = QuantumComp₂.pure c from rfl,
    run₂_pure]
  exact returns_pure c

theorem ReturnsT.bind_all {x : Stage X Z D M good B γ} {k : γ → Stage X Z D M good B β} {c : β}
    (hk : ∀ a, ReturnsT v m₀ c (k a)) : ReturnsT v m₀ c (x.bind k) := by
  unfold ReturnsT
  erw [realizeT_bind₂, run₂_bind]
  exact Returns.bind_all hk

theorem ReturnsT.next (f : Fetch D γ) {K : γ → Stage X Z D M good B β} {c : β}
    (hK : ReturnsT v m₀ c (K (f.get v))) : ReturnsT v m₀ c (f.next K) := by
  unfold ReturnsT
  rw [run_next]
  exact Returns.bind_all fun _ ↦ Returns.bind_all fun _ ↦ hK

theorem RunsE.next (T : Finset Z) (f : Fetch D γ) {K : γ → Stage X Z D M good B β}
    {g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z} (hK : RunsE m₀ v T (K (f.get v)) g) :
    RunsE m₀ v T (f.next K) g := by
  unfold RunsE
  rw [run_next]
  exact (movesE_queryStep m₀ T _ B _ (MovesR.erase m₀ (moves_recStep m₀ f.need) T (g' := id)
    fun _ ↦ rfl)).bind fun _ ↦
      (MovesR.erase m₀ (moves_relabel_frame m₀ _) T (g' := id) fun _ ↦ rfl).bind fun _ ↦ hK

/-- A local relabelling then a return keeps the erased label. -/
theorem runsE_act_relabel (T : Finset Z) {C : QReg} (e : B ≃ C) (r : β) :
    RunsE m₀ v T ((QComp.act (spec := tmplSpec X Z S D M good) (A := B) (B := C)
      (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r) id := by
  unfold RunsE
  have hp : realizeT v ((QComp.act (spec := tmplSpec X Z S D M good) (A := B) (B := C)
      (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r) =
      (QComp.act (spec := recHwSpec X Z S M) (A := B) (B := C) (SubInstrument.relabel e)).bind
        fun _ ↦ QuantumComp₂.pure r := rfl
  rw [hp]
  erw [run₂_act_bind]
  simp only [run₂_pure]
  exact (MovesR.erase m₀ (moves_relabel_frame m₀ _) T (g' := id) fun _ ↦ rfl).bind fun _ ↦
    moves_pure _ r

theorem returnsT_act_relabel {C : QReg} (e : B ≃ C) (r : β) :
    Returns r ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v ((QComp.act (spec := tmplSpec X Z S D M good) (A := B) (B := C)
        (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r))) := by
  have hp : realizeT v ((QComp.act (spec := tmplSpec X Z S D M good) (A := B) (B := C)
      (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r) =
      (QComp.act (spec := recHwSpec X Z S M) (A := B) (B := C) (SubInstrument.relabel e)).bind
        fun _ ↦ QuantumComp₂.pure r := rfl
  rw [hp]
  erw [run₂_act_bind]
  simp only [run₂_pure]
  exact Returns.bind_all fun _ ↦ returns_pure r

end next

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
