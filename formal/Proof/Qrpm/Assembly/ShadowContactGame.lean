module

public import Proof.Qrpm.Assembly.ShadowContactStep
public import Proof.Qrpm.Assembly.SingleBound

@[expose] public section

/-!
# Direct contact with the hidden frozen rows in the unprojected compressed game

The compressed game of `Joint.bare` runs the whole programmed game (installation, signing, the
adversary and the verifier) against `runtimeR`, from the empty hardwired register; rows of the
full frozen register `allMasks w = frozen (material p P (table w)) π (ys w) (fs w)` are installed
by program ports as the run goes. **Contact** (`ShadowContact.Contact`) at the absent sets
`absentH w`, `absentK w`, `absentK' w` of `SingleWiring` is the event that the live databases hold
a cell at a frozen key not yet installed.

* `contactWeight_le_totalWeight`: for every world, the contact weight at the end of the whole
  program is at most the summed hidden masses of its sponge and read calls (`ShadowContact`'s
  deterministic step bound, linear in the masses).
* `contact_mass_bound`: the summed hidden mass of the calls of a set of observed ports, averaged
  over the hidden values, is at most the number of those calls times the per-cell weight `κ`, from
  the independent sources of the hidden cells (`Mass.Sources`, the argument of
  `Mass.single_hybrid`).
* `avg_contactWeight_le`: averaged over the worlds, for an adversary of `q` queries,
  `w(Contact) ≤ (6 q + graphReads p) · 2^-160`; `avg_contactWeight_le_all` averages further over
  `P`, `π`, `R`, and `rpow_inv_two_avg_contactWeight_le` gives the amplitude
  `√w ≤ 12 q / 2^80 + 2^-42`.
* `noContact_of_not_mem_contactSet`: on an enabled world, outside contact the live databases are
  free on the hidden rows `allMasks w \ W` (`Shadow.NoContact`), the hypothesis of the shadow
  event's transfer.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.ShadowContact

open StaticWave _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

section mass

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type}

/-- **The hidden mass of the observed calls**, averaged over the hidden values: at most the number
of calls times the per-cell weight of the sources. -/
theorem contact_mass_bound (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
    (src : Mass.Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q] (ho : ∀ i, Q i → Support.observe i)
    {n : ℕ}
    (hN : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦ if Q i then 1 else 0) n) :
    uavg (fun v ↦ (runtimeR m₀).totalWeight .instruments (portMass Q (H v) (K v) (K' v))
      (realizeT v y) ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤
      n * κ := by
  let ρ := (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  let e : ((s : S) → D s) ≃ Unit × ((s : S) → D s) := (Equiv.punitProd _).symm
  unfold uavg
  refine avg_le_of_sum_le e _ _ fun _ ↦ ?_
  have hv := fun j ↦ (viewBy_runtimeR_of_disc .instruments m₀ y ∅ hy (fun _ ↦ ρ.matrix)
    (lazy_const (D := D) _ ρ.matrix) (fun _ ↦ suppAt_empty _ _) j).viewByOn (fun i ↦ i.isLeft = true)
  exact (Mass.sum_totalWeight_portMass_runtimeR_le_inv .instruments Q m₀ (fun r ↦ r.2.2.1)
    (fun v ↦ realizeT v y) (fun _ ↦ ρ.matrix) (fun _ ↦ ρ.posSemidef) hv inv
    (fun v ↦ (hs v).mono _ fun i _ _ h hi ↦ h (ho i hi)) H K K' κ src hN).trans
      (Qrom.Mass.sum_mul_trace_le _ _ (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one) _)

omit [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)] [AddCommGroup X]
  [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- The hidden mass of a call is that of its sponge port or of its read port. -/
theorem diagMass_extHidSet_le (Hh : Set Z) (Hk Hk' : Set X) (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M)))
      ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M))) ℂ) :
    diagMass (extHidSet (t := recSpec S M) (M := Finset S × M) Hh Hk Hk' i) σ ≤
      portMass (Mass.SpongeQ X Z S M) Hh Hk Hk' i σ +
        portMass (fun i ↦ Qrom.Mass.readPort (X := X) (Z := Z) (S := S) (M' := M) i = true)
          Hh Hk Hk' i σ := by
  have e := congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M) (M := Finset S × M)
    Hh Hk Hk') i) σ
  rcases i with ((i | c) | c) | T
  · simp only [portMass, Mass.SpongeQ, extCls, hwCls, Qrom.Mass.readPort, ↓reduceIte, add_zero,
      Bool.false_eq_true]
    exact e.symm.le
  · simp only [portMass, Mass.SpongeQ, extCls, hwCls, Qrom.Mass.readPort, ↓reduceIte, zero_add,
      Bool.true_eq_false]
    exact e.symm.le
  · have h0 : diagMass (extHidSet (t := recSpec S M) (M := Finset S × M) Hh Hk Hk'
        (.inl (.inr c))) σ = 0 := Finset.sum_eq_zero fun a _ ↦
      Set.indicator_of_notMem (Set.notMem_empty a) _
    rw [h0]
    exact bot_le
  · have h0 : diagMass (extHidSet (t := recSpec S M) (M := Finset S × M) Hh Hk Hk' (.inr T)) σ =
        0 := Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (Set.notMem_empty a) _
    rw [h0]
    exact bot_le

end mass

end leanSphincs.QuantumGame.Qrpm.ShadowContact

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical Kronecker

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (m : M) (b : Adversary Ports)

/-- **Contact** in the world `w`: a live cell at a frozen key not yet installed. -/
def contactSet (w : @World p.params) :
    Set (HwReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) :=
  ShadowContact.Contact (absentH π p P w) (absentK π p P w) (absentK' π p P w)

/-- **The contact weight at the end of the whole unprojected programmed game**, verifier
included. -/
noncomputable def contactWeight (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).eventWeight .instruments
    (hwProjector (contactSet π p P w)) (realizeT w (programmed π p P R us uv b))
    ((SubState.basis ()).matrix ⊗ₖ
      (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix)

/-- On an enabled world, outside contact the live databases are free on the hidden rows of the
full frozen register. -/
theorem noContact_of_not_mem_contactSet {w : @World p.params} (he : enabled π p P w)
    {s : HwReg X Z (Finset (@Paths.Joint.Coord p.params) × M)}
    (hs : s ∉ contactSet π p P w) : Shadow.NoContact (allMasks π p P w) s.2.1 s.1 := by
  refine ShadowContact.noContact_of_not_mem_contact ?_ hs
  exact ⟨fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩,
    fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩,
    fun _ h ↦ ⟨he, Option.isSome_iff_ne_none.mpr h⟩⟩

/-- For every world, the final contact weight is at most the summed hidden masses of the sponge
and read calls. -/
theorem contactWeight_le_totalWeight (w : @World p.params) :
    letI := p.params
    contactWeight π p P R us uv m b w ≤
      (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).totalWeight .instruments
          (portMass (Mass.SpongeQ X Z Paths.Joint.Coord M) (absentH π p P w) (absentK π p P w)
            (absentK' π p P w)) (realizeT w (programmed π p P R us uv b))
          ((SubState.basis ()).matrix ⊗ₖ
            (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix) +
        (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).totalWeight .instruments
          (portMass (fun i ↦ Qrom.Mass.readPort (X := X) (Z := Z) (S := Paths.Joint.Coord)
              (M' := M) i = true) (absentH π p P w) (absentK π p P w) (absentK' π p P w))
          (realizeT w (programmed π p P R us uv b))
          ((SubState.basis ()).matrix ⊗ₖ
            (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix) := by
  let _ := p.params
  refine (ShadowContact.eventWeight_contact_runtimeR_le (absentH π p P w) (absentK π p P w)
    (absentK' π p P w) .instruments _ (realizeT w (programmed π p P R us uv b))
    (SubState.basis ())).trans ?_
  refine le_trans ?_ (totalWeight_add_weight _ _ _ _ _ _).le
  exact totalWeight_le_totalWeight _ _ (fun i σ _ ↦ ShadowContact.diagMass_extHidSet_le _ _ _ i σ)
    _ ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z)
      ((∅ : Finset Paths.Joint.Coord), m)).init).posSemidef

/-- **The contact weight of the whole unprojected programmed game**, averaged over the worlds:
at most `(6 q + graphReads p) · 2^-160`. -/
theorem avg_contactWeight_le {q : ℕ} (hb : Bounded b q p.limit) :
    avg (contactWeight π p P R us uv m b) ≤ (6 * q + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  let _ := p.params
  have hs : ∀ w : World, (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).ForallQueries .instruments
      (Mass.invSupp (runtimeR ((∅ : Finset Paths.Joint.Coord), m)) Support.observe
        (valid π p P w)) (realizeT w (programmed π p P R us uv b))
      ((SubState.basis ()).matrix ⊗ₖ
        (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix) := by
    intro w
    refine (programmed_witnessed π p P R us uv b m w (SubState.basis ()).matrix).mono _ ?_
    exact fun _ _ _ h hi a hn ↦ Classical.byContradiction fun ha ↦ hn (h hi a ha)
  have h1 := ShadowContact.contact_mass_bound ((∅ : Finset Paths.Joint.Coord), m)
    (programmed π p P R us uv b) (programmed_legal π p P R us uv b).disc (valid π p P) hs
    (absentH π p P) (absentK π p P) (absentK' π p P) _ (sources π p P M)
    (Mass.SpongeQ X Z Paths.Joint.Coord M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h) (n := 6 * q)
    (fun w ↦ by rw [← Mass.spongeCharge_eq]; exact programmed_sponge π p P R us uv hb w)
  have h2 := ShadowContact.contact_mass_bound ((∅ : Finset Paths.Joint.Coord), m)
    (programmed π p P R us uv b) (programmed_legal π p P R us uv b).disc (valid π p P) hs
    (absentH π p P) (absentK π p P) (absentK' π p P) _ (sources π p P M)
    (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h)
    (programmed_reads π p P R us uv hb)
  refine (avg_mono (contactWeight_le_totalWeight π p P R us uv m b)).trans ?_
  rw [avg_add]
  refine (add_le_add h1 h2).trans_eq ?_
  push_cast
  ring

/-- **Averaged over all the randomness of the compressed game.** -/
theorem avg_contactWeight_le_all {q : ℕ} (hb : Bounded b q p.limit) :
    avg (fun P : Word ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun R : Bases ↦
      avg (contactWeight π p P R us uv m b)) ≤ (6 * q + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
  avg_le fun P ↦ avg_le fun π ↦ avg_le fun R ↦ avg_contactWeight_le π p P R us uv m b hb

/-- **The contact amplitude**: `√w(Contact) ≤ 12 q / 2^80 + 2^-42`. -/
theorem rpow_inv_two_avg_contactWeight_le {q : ℕ} (hb : Bounded b q p.limit) :
    avg (fun P : Word ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun R : Bases ↦
      avg (contactWeight π p P R us uv m b)) ^ (2⁻¹ : ℝ) ≤
        12 * q / 2^80 + (2^42 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.rpow_le_rpow (avg_contactWeight_le_all p us uv m b hb) (by norm_num)).trans ?_
  refine le_trans ?_ (hiding_le p q)
  have h6 : (6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤
      4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · push_cast
      calc (6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹
          = 1 * ((6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := (one_mul _).symm
        _ ≤ (4 * (6 * q)) * ((6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            gcongr
            have : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
            calc (1 : ℝ≥0∞) ≤ q := this
              _ ≤ 4 * (6 * q) := by
                calc (q : ℝ≥0∞) = 1 * (1 * q) := by ring
                  _ ≤ 4 * (6 * q) := by gcongr <;> norm_num
        _ = _ := by ring
  calc ((6 * q + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)
      = ((6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + graphReads p * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^
          (2⁻¹ : ℝ) := by rw [add_mul]
    _ ≤ ((6 * q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) +
          (graphReads p * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ ≤ hiddenAmp p q := by
        rw [hiddenAmp, Mass.hybTermS]
        exact add_le_add (ENNReal.rpow_le_rpow h6 (by norm_num)) le_rfl

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

end
