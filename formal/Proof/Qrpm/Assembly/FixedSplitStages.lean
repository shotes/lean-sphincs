module

public import Proof.Qrpm.Assembly.FixedSplitQrpm
public import Proof.Qrpm.Assembly.FixedTrialCommit
public import Proof.Quantum.Games.Restriction

@[expose] public section

/-!
# The static sector split of the QRPM pruned game: `k`, then `k'`, then `h`

Fix the public parameter `A` and the graph data `data` of the honest trials and the permutation
`π`. The three registries of the trials:

* **(I) `k` at the trial rates** `regK A data = (∅, rates, ∅)`;
* **(II) `k'` at the trial `ξ`** `regK' a = (∅, ∅, xis a)`, for the `k` table `a` on the rates
  (`ξ = (π (x, k x)).1` reads `k` at the rate only);
* **(III) `h` at the trial caps** `regH a b = (caps a b, ∅, ∅)`, for the `k'` table `b` on `xis a`.

**The stages** (`split_k`, `split_k'`, `split_h`). Each is one registry partition of the pruned
game (`pruned_split_reg`):

* (I) for the actual clear family, if no frozen `k` row is a trial rate (`¬KHit`): the `H_msg`
  labels never have a trial rate as `k` cell (`clean_regK`);
* (II) for the actual clear family, in a `k` sector `a`, if no frozen `k'` row is a trial `ξ`
  (`¬K'Hit`) and every window is clean at the frozen `k'` cells (`Clean (regK' a)`);
* (III) for any clear family invariant off the caps (e.g. `clearOff (regH a b)`, which drops the
  windows meeting the caps at frozen labels: `clearOff_regH_invariant`), in a `(k, k')` sector
  `(a, b)`, if no installed cap is a trial cap (`¬HHit`).

**The starting weights** (`cut3_eq`, `wt_cut3_le`): the three cuts compose to the registry sector of
`regAll a b = (caps a b, rates, xis a)`, of weight at most
`|X|⁻¹ ^ #caps · |Z|⁻¹ ^ #rates · |Z|⁻¹ ^ #xis` at the entry.

**The uniform conditional distribution of the `h` cut** (`avg_caps_not_committed_le`): on injective
caps, the honest table `keccakAt π k k' h` is committed for all but a `2^-73` fraction of the
tables `c` on the caps (the commitment reads `h` only at the caps, and `k`, `k'` only through
`a`, `b`).
-/

open Finset
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

open StaticWave StaticWave.Triple StaticWave.GraphSigner _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped
  Private Paths Core GraphLabels Load Spec GraphRuntime.Staged GraphRuntime.Staged.Pruning
  QuantumBridge Security Security.GraphView Concrete leanSphincs.Quantum.Selection
open FixedTrial (trialRate trialXi trialCap mem_trials)
open leanSphincs.QuantumGame.Qrom.Assembly.Commit (Committed)

/-! ## The registries of the trials -/

section regs

variable [Params] (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z))

/-- The trial rates. -/
noncomputable def rates : Finset X := FixedTrial.trials.image fun q ↦ trialRate A data q.1 q.2

/-- **(I)** `k` at the trial rates. -/
noncomputable abbrev regK : Registry X Z := (∅, rates A data, ∅)

/-- The `k` table of a table on the rates. -/
noncomputable def kOf (a : ↥(rates A data) → Z) : X → Z := Sector.extendFn _ a

/-- The trial `ξ` in the `k` sector `a`. -/
noncomputable def xis (a : ↥(rates A data) → Z) : Finset X :=
  FixedTrial.trials.image fun q ↦ trialXi A data π (kOf A data a) q.1 q.2

/-- **(II)** `k'` at the trial `ξ`. -/
noncomputable abbrev regK' (a : ↥(rates A data) → Z) : Registry X Z := (∅, ∅, xis A data π a)

/-- The `k'` table of a table on the `ξ`. -/
noncomputable def kOf' (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) : X → Z :=
  Sector.extendFn _ b

/-- The trial caps in the `(k, k')` sector `(a, b)`. -/
noncomputable def caps (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) : Finset Z :=
  FixedTrial.trials.image fun q ↦ trialCap A data π (kOf A data a) (kOf' A data π a b) q.1 q.2

/-- **(III)** `h` at the trial caps. -/
noncomputable abbrev regH (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) :
    Registry X Z := (caps A data π a b, ∅, ∅)

/-- **The combined registry.** -/
noncomputable abbrev regAll (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) :
    Registry X Z := (caps A data π a b, rates A data, xis A data π a)

variable {A data π}

theorem trialRate_mem_rates {q : OtsKey × ℕ} (hq : q ∈ FixedTrial.trials) :
    trialRate A data q.1 q.2 ∈ rates A data :=
  mem_image_of_mem _ hq

theorem trialXi_mem_xis (a : ↥(rates A data) → Z) {q : OtsKey × ℕ} (hq : q ∈ FixedTrial.trials) :
    trialXi A data π (kOf A data a) q.1 q.2 ∈ xis A data π a :=
  mem_image_of_mem _ hq

theorem trialCap_mem_caps (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z)
    {q : OtsKey × ℕ} (hq : q ∈ FixedTrial.trials) :
    trialCap A data π (kOf A data a) (kOf' A data π a b) q.1 q.2 ∈ caps A data π a b :=
  mem_image_of_mem _ hq

end regs

/-! ## The path off the registries -/

section path

variable [Params] {A : PublicParameter} {data : PublicData} {π : Equiv.Perm (X × Z)}
  {mat : Mat} {y : Round → X} {f : JointKey}

theorem pathOff_regK (h : ¬FixedTrial.KHit mat y A data) : PathOff (regK A data) mat π y f := by
  intro r
  refine ⟨notMem_empty _, fun hx ↦ h ?_, notMem_empty _⟩
  obtain ⟨q, hq, he⟩ := mem_image.1 hx
  exact ⟨q, hq, r, he.symm⟩

theorem pathOff_regK' (a : ↥(rates A data) → Z)
    (h : ¬FixedTrial.K'Hit mat π y f A data (kOf A data a)) :
    PathOff (regK' A data π a) mat π y f := by
  intro r
  refine ⟨notMem_empty _, notMem_empty _, fun hx ↦ h ?_⟩
  obtain ⟨q, hq, he⟩ := mem_image.1 hx
  exact ⟨q, hq, r, he⟩

theorem pathOff_regH (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z)
    (h : ¬FixedTrial.HHit mat π y f A data (kOf A data a) (kOf' A data π a b)) :
    PathOff (regH A data π a b) mat π y f := by
  intro r
  refine ⟨fun hz ↦ h ?_, notMem_empty _, notMem_empty _⟩
  obtain ⟨q, hq, he⟩ := mem_image.1 hz
  exact ⟨q, hq, r, he⟩

theorem pathOff_regAll (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z)
    (h₁ : ¬FixedTrial.KHit mat y A data) (h₂ : ¬FixedTrial.K'Hit mat π y f A data (kOf A data a))
    (h₃ : ¬FixedTrial.HHit mat π y f A data (kOf A data a) (kOf' A data π a b)) :
    PathOff (regAll A data π a b) mat π y f := fun r ↦
  ⟨(pathOff_regH (π := π) (f := f) a b h₃ r).1, (pathOff_regK (π := π) (f := f) h₁ r).2.1,
    (pathOff_regK' (π := π) (f := f) a h₂ r).2.2⟩

end path

/-! ## The stages -/

section stages

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)
  (A : @PublicParameter p.params) (data : @PublicData p.params)

/-- The `H_msg` windows are clean for the trial rates. -/
theorem clean_regK (m : Req) (w : Word) :
    letI := p.params
    Clean π p P y f (regK A data) m w := by
  let _ := p.params
  refine clean_rates π p P y f A data (fun x hx ↦ ?_) m w
  obtain ⟨q, _, he⟩ := mem_image.1 hx
  exact ⟨q.1, q.2, he.symm⟩

/-- **Stage (I): `k` at the trial rates.** -/
theorem split_k (h : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data) :
    letI := p.params
    prunedAt π p P T y f us uv m₀ b =
      ∑' ta : RegTab (regK A data), prunedWith π p P T y f us uv m₀ b (clear π p P y f M)
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data)
          (extend3 (regK A data) ta)) (entry π p P T y f m₀)) := by
  let _ := p.params
  exact pruned_split_reg π p P T y f us uv m₀ b (regK A data) (pathOff_regK h) _
    (fun _ m w ↦ clear_invariant π p P y f _ (clean_regK π p P y f A data m w)) _
    (decNoBot_entry π p P T y f m₀)

/-- **Stage (II): `k'` at the trial `ξ`**, in the `k` sector `a`. -/
theorem split_k' (a : ↥(@rates p.params A data) → Z)
    (h : letI := p.params; ¬FixedTrial.K'Hit (material p P T) π y f A data (kOf A data a))
    (hclean : letI := p.params; ∀ m w, Clean π p P y f (regK' A data π a) m w)
    (ρ : SubState (U × Store p M)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    letI := p.params
    prunedWith π p P T y f us uv m₀ b (clear π p P y f M) ρ =
      ∑' tb : RegTab (regK' A data π a), prunedWith π p P T y f us uv m₀ b (clear π p P y f M)
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a)
          (extend3 (regK' A data π a) tb)) ρ) := by
  let _ := p.params
  exact pruned_split_reg π p P T y f us uv m₀ b (regK' A data π a) (pathOff_regK' a h) _
    (fun _ m w ↦ clear_invariant π p P y f _ (hclean m w)) ρ hρ

/-- **Stage (III): `h` at the trial caps**, in the `(k, k')` sector `(a, b)`, for any clear family
invariant off the caps. -/
theorem split_h (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (h : letI := p.params;
      ¬FixedTrial.HHit (material p P T) π y f A data (kOf A data a) (kOf' A data π a b'))
    (G : ∀ B : QReg, Req → Word → Set (B × Store p M))
    (hG : letI := p.params; ∀ (B : QReg) m w, Invariant (regH A data π a b') (G B m w))
    (ρ : SubState (U × Store p M)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    letI := p.params
    prunedWith π p P T y f us uv m₀ b G ρ =
      ∑' tc : RegTab (regH A data π a b'), prunedWith π p P T y f us uv m₀ b G
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regH A data π a b')
          (extend3 (regH A data π a b') tc)) ρ) := by
  let _ := p.params
  exact pruned_split_reg π p P T y f us uv m₀ b (regH A data π a b') (pathOff_regH a b' h) G hG ρ
    hρ

/-- The clear family restricted to the windows clean at the caps is invariant off the caps. -/
theorem clearOff_regH_invariant (a : ↥(@rates p.params A data) → Z)
    (b' : ↥(@xis p.params A data π a) → Z) (B : QReg) (m : Req) (w : Word) :
    letI := p.params
    Invariant (regH A data π a b') (clearOff M π p P y f (regH A data π a b') B m w) := by
  let _ := p.params
  exact clearOff_invariant π p P y f (regH A data π a b') B m w

/-! ## The composed cut and its starting weight -/

/-- **The three cuts compose to the sector of the combined registry.** -/
theorem cut3_eq (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (ta : (Z → X) × (X → Z) × (X → Z)) (tb : (Z → X) × (X → Z) × (X → Z))
    (tc : (Z → X) × (X → Z) × (X → Z)) (ρ : SubState (U × Store p M)) :
    letI := p.params
    Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regH A data π a b') tc)
      (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a) tb)
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data) ta) ρ)) =
    Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regAll A data π a b')
      (tc.1, ta.2.1, tb.2.2)) ρ := by
  let _ := p.params
  rw [ecut_ecut (secSet3 _ (regK' A data π a) tb) (secSet3 _ (regK A data) ta)
      {s | s ∈ secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a) tb ∧
        s ∈ secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data) ta} fun _ ↦ Iff.rfl,
    ecut_ecut (secSet3 _ (regH A data π a b') tc)
      {s | s ∈ secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a) tb ∧
        s ∈ secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data) ta}
      (secSet3 _ (regAll A data π a b') (tc.1, ta.2.1, tb.2.2)) fun s ↦ ?_]
  simp only [secSet3, SecEvent3, Set.mem_ofPred_eq, notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, and_true]
  exact ⟨fun ⟨h₁, h₃, h₂⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, h₂⟩⟩

/-- **The starting weight of a `(k, k', h)` sector of the entry**: at most
`|X|⁻¹ ^ #caps · |Z|⁻¹ ^ #rates · |Z|⁻¹ ^ #xis`, on a path off the three registries. -/
theorem wt_cut3_le (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (h₁ : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (h₂ : letI := p.params; ¬FixedTrial.K'Hit (material p P T) π y f A data (kOf A data a))
    (h₃ : letI := p.params;
      ¬FixedTrial.HHit (material p P T) π y f A data (kOf A data a) (kOf' A data π a b'))
    (ta tb tc : (Z → X) × (X → Z) × (X → Z)) :
    letI := p.params
    Cut.wt (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regH A data π a b') tc)
      (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a) tb)
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data) ta)
          (entry π p P T y f m₀)))) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ (caps A data π a b').card *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ (rates A data).card *
          (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (xis A data π a).card) := by
  let _ := p.params
  rw [cut3_eq π p A data a b' ta tb tc]
  exact wt_entry_le π p P T y f m₀ (regAll A data π a b') (pathOff_regAll a b' h₁ h₂ h₃) _

end stages

/-! ## The uniform conditional distribution of the `h` cut -/

section commit

variable [Params] {A : PublicParameter} {data : PublicData} {π : Equiv.Perm (X × Z)}

/-- The trial values read `h` only at the caps. -/
theorem committed_extend_iff (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) (h : Z → X) :
    Committed A data (FixedTrial.keccakAt π (kOf A data a) (kOf' A data π a b)
        (Sector.extendFn (caps A data π a b) fun z ↦ h z.1)) ↔
      Committed A data (FixedTrial.keccakAt π (kOf A data a) (kOf' A data π a b) h) :=
  FixedTrial.committed_congr_caps (P := A) (data := data) (π := π) (k := kOf A data a)
    (k' := kOf' A data π a b) fun key hk c hc ↦
      Sector.extendFn_of_mem (fun z : ↥(caps A data π a b) ↦ h z.1)
        (trialCap_mem_caps (q := (key, c)) a b (mem_trials.2 ⟨hk, hc⟩))

/-- **The uniform conditional distribution of the `h` cut.** In a `(k, k')` sector with injective
caps, all but a `2^-73` fraction of the tables on the caps give a committed honest table. -/
theorem avg_caps_not_committed_le (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z)
    (hinj : FixedTrial.CapInj A data π (kOf A data a) (kOf' A data π a b))
    (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun c : ↥(caps A data π a b) → X ↦ flag (¬Committed A data
      (FixedTrial.keccakAt π (kOf A data a) (kOf' A data π a b)
        (Sector.extendFn (caps A data π a b) c)))) ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  rw [← avg_restrict (Function.Embedding.subtype (· ∈ caps A data π a b))]
  refine le_trans (le_of_eq (avg_congr fun h ↦ ?_)) (FixedTrial.avg_not_committed_le hinj hkeys)
  exact congrArg flag (propext (not_congr (committed_extend_iff a b h)))

end commit

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
