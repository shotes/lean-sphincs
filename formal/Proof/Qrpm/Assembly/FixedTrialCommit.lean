module

public import Proof.Qrpm.Assembly.FixedTrialRates
public import Proof.Qrom.Assembly.CommitTarget
public import Proof.Quantum.Fibers.Rate
public import Proof.Quantum.StaticWave.WotsBound

@[expose] public section

/-!
# The static WOTS+C commitment of the QRPM, for fixed `(π, k, k')`

Fix the profile, the public parameter `A`, the graph data `data`, `π` and the keys `k`, `k'`. The
honest table is the actual Keccak-256 `keccakAt π k k' h` of `spongePerm (h, k, k') π`. Each honest
trial reads `h` at its `h` cell `κ = trialCap` only, through the projection `out256 (ξ + h κ)`
(`FixedTrialRates.keccakOf_keyTrial`).

* **Reading `h` at the trial caps** (`agreeTrials_of_caps`): tables of `h`, `h'` agreeing at the
  caps of the active trials agree on the honest trials; committedness, the selections, the layer
  searches and the static selection memory are the same (`committed_congr_caps`,
  `selection_congr_caps`, `encodingsWith_congr_caps`, `staticSel_congr_caps`). The private game's
  Keccak-256 at bases (`keccakTable (withBases (publicH σ) R)`) agrees with `keccakAt` on the
  trials (`agreeTrials_withBases`, `66 ≠ 112` bytes).
* **No co-hit** (`staticSel_spec_caps`): on a committed table, the memory of a valid key is its
  first accepted trial, and no other trial below the cutoff carries the selected digest, in the
  projected form.
* **The shift** (`shift`, `shift_trialCap`): when the caps are injective on the active trials
  (`CapInj`), one function `shift` takes every trial cap to the trial's `ξ`. Then the trial values of
  `h` are the projections of the table `shift + h` at the caps (`keccakAt_keyTrial_shift`); a
  translation keeps `h` uniform.
* **The bound** (`avg_not_committed_le`, per profile `avg_not_committed_profile`): for injective
  caps, a uniform `h` gives a table that is not committed with probability at most `2^-73`
  (`Commit.prob_exists_keyBad_le`, `Commit.budget_le`).
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete Completeness
  TargetSum
  leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

section fixed

variable [Params] (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k k' : X → Z)

/-- **The actual Keccak-256 table** of `spongePerm (h, k, k') π`. -/
def keccakAt (h : Z → X) : QueryImpl HashSpec Id :=
  Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π))

theorem keccakAt_keyTrial (h : Z → X) (key : OtsKey) (c : ℕ) :
    keccakAt π k k' h (keyTrial P data key c) =
      out256 (trialXi P data π k key c + h (trialCap P data π k k' key c)) :=
  keccakOf_keyTrial P data π k k' h key c

/-! ### Reading `h` at the trial caps -/

variable {P data π k k'} in
theorem agreeTrials_of_caps {h h' : Z → X}
    (hh : ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      h (trialCap P data π k k' key c) = h' (trialCap P data π k k' key c)) :
    AgreeTrials P data (keccakAt π k k' h) (keccakAt π k k' h') := fun i hi l c hc ↦ by
  show keccakAt π k k' h (keyTrial P data (keyAt i l) c) =
    keccakAt π k k' h' (keyTrial P data (keyAt i l) c)
  rw [keccakAt_keyTrial, keccakAt_keyTrial, hh _ (keyAt_mem_activeKeys hi l) c hc]

variable {P data π k k'}

theorem committed_congr_caps {h h' : Z → X}
    (hh : ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      h (trialCap P data π k k' key c) = h' (trialCap P data π k k' key c)) :
    Committed P data (keccakAt π k k' h) ↔ Committed P data (keccakAt π k k' h') :=
  committed_congr P data (agreeTrials_of_caps hh)

theorem selection_congr_caps {h h' : Z → X}
    (hh : ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      h (trialCap P data π k k' key c) = h' (trialCap P data π k k' key c))
    {i : Index} (hi : Landed i) (l : Layer) :
    selection P data (keccakAt π k k' h) i l = selection P data (keccakAt π k k' h') i l :=
  selection_congr P data (agreeTrials_of_caps hh) hi l

theorem encodingsWith_congr_caps {h h' : Z → X}
    (hh : ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      h (trialCap P data π k k' key c) = h' (trialCap P data π k k' key c))
    {i : Index} (hi : Landed i) :
    encodingsWith selectionCutoff (keccakAt π k k' h) P data i =
      encodingsWith selectionCutoff (keccakAt π k k' h') P data i :=
  encodingsWith_congr P data (agreeTrials_of_caps hh) hi

/-- **The static selection memory reads `h` only at the trial caps** (on committed tables). -/
theorem staticSel_congr_caps {h h' : Z → X} (hc : Committed P data (keccakAt π k k' h))
    (hh : ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      h (trialCap P data π k k' key c) = h' (trialCap P data π k k' key c))
    {K : OtsKey} (hK : K ∈ activeKeys) :
    staticSel P data (keccakAt π k k' h') K = staticSel P data (keccakAt π k k' h) K :=
  staticSel_congr hc (agreeTrials_of_caps hh) hK

/-- **No co-hit, in the projected form.** On a committed table the memory of a valid key is the
cell and digest of its first accepted trial `c`, and no other trial below the cutoff carries the
digest. -/
theorem staticSel_spec_caps {h : Z → X} (hc : Committed P data (keccakAt π k k' h)) {i : Index}
    (hi : Landed i) (l : Layer) :
    ∃ c < selectionCutoff, ∃ w,
      staticSel P data (keccakAt π k k' h) (keyAt i l) =
        some (address (trialInput P data i l c).val, leanSphincs.Completeness.pack w) ∧
      decodeOutput (out256 (trialXi P data π k (keyAt i l) c +
        h (trialCap P data π k k' (keyAt i l) c))) = some w ∧
      ∀ c' < selectionCutoff, c' ≠ c →
        truncateHash (out256 (trialXi P data π k (keyAt i l) c' +
          h (trialCap P data π k k' (keyAt i l) c'))) ≠ leanSphincs.Completeness.pack w := by
  obtain ⟨c, hcL, w, hs, hw, hother⟩ := staticSel_spec hc hi l
  refine ⟨c, hcL, w, hs, ?_, fun c' hc' hne ↦ ?_⟩
  · rw [← keccakAt_keyTrial]
    exact hw
  · rw [← keccakAt_keyTrial]
    exact hother c' hc' hne

/-! ### The private game's table -/

variable (P data π k k') in
/-- The private game's Keccak-256 at bases agrees with `keccakAt` on the trials. -/
theorem agreeTrials_withBases (h : Z → X) (R : Private.Bases) :
    AgreeTrials P data
      (StaticWave.Wots.keccakTable (Private.withBases
        (publicH (Core.toKeccak (spongePerm (h, k, k') π))) R))
      (keccakAt π k k' h) := fun i _ l c _ ↦
  GraphLabels.keccakTable_withBases_eq _ R _ (by
    show (keyTrial P data (keyAt i l) c).length ≠ 112
    rw [keyTrial_length66]
    norm_num)

/-! ### The shift -/

variable (P data π k k')

open scoped Classical in
/-- **The shift**: every active trial cap to the trial's `ξ`, `0` elsewhere. -/
noncomputable def shift (z : Z) : X :=
  if hz : ∃ q ∈ activeKeys ×ˢ range selectionCutoff, trialCap P data π k k' q.1 q.2 = z then
    trialXi P data π k hz.choose.1 hz.choose.2
  else 0

/-- **The caps are injective on the active trials.** -/
def CapInj : Prop :=
  ∀ key ∈ activeKeys, ∀ key' ∈ activeKeys, ∀ c < selectionCutoff, ∀ c' < selectionCutoff,
    trialCap P data π k k' key c = trialCap P data π k k' key' c' → key = key' ∧ c = c'

variable {P data π k k'}

theorem shift_trialCap (hinj : CapInj P data π k k') {key : OtsKey} (hk : key ∈ activeKeys)
    {c : ℕ} (hc : c < selectionCutoff) :
    shift P data π k k' (trialCap P data π k k' key c) = trialXi P data π k key c := by
  have hz : ∃ q ∈ activeKeys ×ˢ range selectionCutoff,
      trialCap P data π k k' q.1 q.2 = trialCap P data π k k' key c :=
    ⟨(key, c), mem_product.2 ⟨hk, mem_range.2 hc⟩, rfl⟩
  unfold shift
  split
  · rename_i hz'
    obtain ⟨hm, he⟩ := hz'.choose_spec
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    obtain ⟨e1, e2⟩ := hinj _ h1 key hk _ (mem_range.1 h2) c hc he
    rw [e1, e2]
  · exact absurd hz ‹_›

/-- **The trial values of `h` are the projections of `shift + h` at the caps.** -/
theorem keccakAt_keyTrial_shift (hinj : CapInj P data π k k') (h : Z → X) {key : OtsKey}
    (hk : key ∈ activeKeys) {c : ℕ} (hc : c < selectionCutoff) :
    keccakAt π k k' h (keyTrial P data key c) =
      Quantum.Fibers.rateOutput ((shift P data π k k' + h) (trialCap P data π k k' key c)) := by
  rw [keccakAt_keyTrial, Pi.add_apply, shift_trialCap hinj hk hc]
  rfl

/-! ### The bound -/

/-- **The committed-table bound for fixed `(π, k, k')`, before the numbers**: on injective trial
caps, the union over the active keys of the per-key budget. -/
theorem avg_not_committed_le_budget (hinj : CapInj P data π k k') :
    avg (fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h))) ≤
      (#activeKeys : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
        ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  let _ : SampleableType (Z → X) := SampleableType.ofFintype _
  let E : (Z → X) → Prop := fun G ↦ ∃ key ∈ activeKeys, KeyBad selectionCutoff fun c ↦
    Quantum.Fibers.rateOutput (G (trialCap P data π k k' key c))
  have hq : ∀ h : Z → X, ¬Committed P data (keccakAt π k k' h) →
      E (Equiv.addLeft (shift P data π k k') h) := by
    intro h hh
    obtain ⟨key, hk, hb⟩ := (not_committed_iff P data _).1 hh
    exact ⟨key, hk, (keyBad_congr fun c hc ↦ keccakAt_keyTrial_shift hinj h hk hc).1 hb⟩
  calc avg (fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h)))
      ≤ avg (fun h : Z → X ↦ flag (E (Equiv.addLeft (shift P data π k k') h))) :=
        avg_mono fun h ↦ flag_mono (hq h)
    _ = avg (fun G : Z → X ↦ flag (E G)) :=
        avg_equiv (Equiv.addLeft (shift P data π k k')) fun G ↦ flag (E G)
    _ = Pr{let G ← $ᵗ (Z → X)}[E G] := StaticWave.Wots.avg_flag_eq_prob E
    _ ≤ (#activeKeys : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
          ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        prob_exists_keyBad_le Quantum.Fibers.rateOutput _ Quantum.Fibers.card_rateOutput_fiber
          activeKeys (fun key c ↦ trialCap P data π k k' key c)
          fun key hk c hc c' hc' e ↦ (hinj key hk key hk c hc c' hc' e).2

/-- **The committed-table bound for fixed `(π, k, k')`.** On injective trial caps, a uniform `h`
gives an actual Keccak-256 table that is not committed with probability at most `2^-73`, whenever
there are at most `2^31` active keys. -/
theorem avg_not_committed_le (hinj : CapInj P data π k k') (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h))) ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  (avg_not_committed_le_budget hinj).trans (budget_le (card_activeKeys_le.trans hkeys))

end fixed

/-- **Per profile.** -/
theorem avg_not_committed_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)) (k k' : X → Z),
      CapInj A data π k k' →
      avg (fun h : Z → X ↦ flag (¬Committed A data (keccakAt π k k' h))) ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  letI := p.params
  fun _ _ _ _ _ hinj ↦ avg_not_committed_le hinj (keyBound_profile_le p)

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
