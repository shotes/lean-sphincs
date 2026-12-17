module

public import Proof.Qrpm.Assembly.RepeatTrial

@[expose] public section

/-!
# A repeated scan on its page

A repeated request scans the same window again with the actual calls (`scanV false`). Its page
records, for every visited candidate `b`, the answers `q b = (z₁, z₂, x)` of the three reads of
its digest call; the digests are `yq q b` and the transcript is `grindR hit (yq q) bs`, a failed
(exhausted) transcript included. On a substate whose decompressed contents at all physical read
locations of the page are those answers (`RepV q bs`):

* `scan_repeat_eq`, `scan_repeat_le`: **the scan returns the transcript of the page** on every
  branch and keeps every memory-blind diagonal mass exactly (no resampling, only the memory moves):
  a continuation paying (at most) `c` times the mass of a memory-blind event `Bad` on the
  post-states, at the transcript of the page, pays (at most) `c` times the mass of `Bad` before the
  scan; every property `E` of the decompressed databases and hardwired cells is kept along the way.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree)
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

local notation "St" => Live.State X Z S M

/-- The digest of candidate `b` on the page `q`. -/
noncomputable def yq (q : Base → Ans) (b : Base) : HashOutput := outq π (inState (inp b)) (q b)

/-- **The page of a scan**: the read locations of every visited candidate hold its answers. -/
noncomputable def RepV (q : Base → Ans) : List Base → Set St
  | [] => Set.univ
  | b :: bs => FixCall π (inState (inp b)) (q b) ∩
      (if hit (yq π inp q b) then Set.univ else RepV q bs)

theorem dbFree_repV (q : Base → Ans) (bs : List Base) :
    DbFree (RepV (S := S) (M := M) π inp hit q bs) := by
  induction bs with
  | nil => exact fun _ _ _ _ _ ↦ trivial
  | cons b bs ih =>
    refine (dbFree_fixCall π _ _).inter ?_
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      exact fun _ _ _ _ _ ↦ trivial
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem grindR_yq_cons (q : Base → Ans) (b : Base) (bs : List Base) :
    grindR hit (yq π inp q) (b :: bs) =
      (b, yq π inp q b) :: if hit (yq π inp q b) then [] else grindR hit (yq π inp q) bs := rfl

theorem payoff_scan_step (b : Base) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr)) :
    ∀ y, Payoff (fun σ ↦ if hit y then G [(b, y)] σ else
      scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, y) :: tr)) σ) := fun y ↦ by
  by_cases h : hit y
  · simp only [h, ↓reduceIte]
    exact hG _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact payoff_scanV m₀ π inp u hit false bs fun tr ↦ hG _

/-- **A repeated scan on its page, against a continuation bounded by `c` times a memory-blind
mass at the transcript of the page.** -/
theorem scan_repeat_le {E : Set St} (hE : DbFree E) {Bad : Set St} (hB : MemBlind Bad)
    (q : Base → Ans) (bs : List Base) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    (hG : ∀ tr, Payoff (G tr)) {c : ℝ≥0∞}
    (hc : ∀ σ : SubState (A × St), DSupp E σ.matrix →
      G (grindR hit (yq π inp q) bs) σ ≤ c * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hρ : DSupp (E ∩ RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ ≤ c * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  induction bs generalizing G ρ with
  | nil => exact hc ρ (hρ.mono Set.inter_subset_left)
  | cons b bs ih =>
    show trial m₀ π false (inState (inp b)) (u (inp b)) _ ρ ≤ _
    have hE' : DbFree (E ∩ (if hit (yq π inp q b) then Set.univ else RepV π inp hit q bs)) :=
      hE.inter (by
        by_cases h : hit (yq π inp q b) = true
        · simp only [h, ↓reduceIte]
          exact fun _ _ _ _ _ ↦ trivial
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact dbFree_repV π inp hit q bs)
    refine trial_repeat_le m₀ π hE' (inState (inp b)) (q b) (u (inp b)) hB
      (payoff_scan_step m₀ π inp u hit b bs hG) (fun σ hσ ↦ ?_)
      (hρ.mono (by rintro t ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, h₃⟩, h₂⟩))
    change (if hit (yq π inp q b) then G [(b, yq π inp q b)] σ else
      scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, yq π inp q b) :: tr)) σ) ≤ _
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      have e := hc σ (hσ.mono Set.inter_subset_left)
      rwa [grindR_yq_cons, h, ite_eq_left rfl] at e
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih (fun tr ↦ hG _) (fun σ' hσ' ↦ ?_) ?_
      · have e := hc σ' hσ'
        rwa [grindR_yq_cons, ite_eq_right h] at e
      · refine hσ.mono ?_
        rintro t ⟨h₁, h₂⟩
        simp only [h, Bool.false_eq_true, ↓reduceIte] at h₂
        exact ⟨h₁, h₂⟩

/-- **A repeated scan on its page, against a continuation paying `c` times a memory-blind mass at
the transcript of the page**: it pays exactly `c` times the mass before the scan. -/
theorem scan_repeat_eq {E : Set St} (hE : DbFree E) {Bad : Set St} (hB : MemBlind Bad)
    (q : Base → Ans) (bs : List Base) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    (hG : ∀ tr, Payoff (G tr)) {c : ℝ≥0∞}
    (hc : ∀ σ : SubState (A × St), DSupp E σ.matrix →
      G (grindR hit (yq π inp q) bs) σ = c * diagMass {a | a.2 ∈ Bad} σ.matrix)
    {ρ : SubState (A × St)} (hρ : DSupp (E ∩ RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ = c * diagMass {a | a.2 ∈ Bad} ρ.matrix := by
  induction bs generalizing G ρ with
  | nil => exact hc ρ (hρ.mono Set.inter_subset_left)
  | cons b bs ih =>
    show trial m₀ π false (inState (inp b)) (u (inp b)) _ ρ = _
    have hE' : DbFree (E ∩ (if hit (yq π inp q b) then Set.univ else RepV π inp hit q bs)) :=
      hE.inter (by
        by_cases h : hit (yq π inp q b) = true
        · simp only [h, ↓reduceIte]
          exact fun _ _ _ _ _ ↦ trivial
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact dbFree_repV π inp hit q bs)
    refine trial_repeat_eq m₀ π hE' (inState (inp b)) (q b) (u (inp b)) hB
      (payoff_scan_step m₀ π inp u hit b bs hG) (fun σ hσ ↦ ?_)
      (hρ.mono (by rintro t ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, h₃⟩, h₂⟩))
    change (if hit (yq π inp q b) then G [(b, yq π inp q b)] σ else
      scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, yq π inp q b) :: tr)) σ) = _
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      have e := hc σ (hσ.mono Set.inter_subset_left)
      rwa [grindR_yq_cons, h, ite_eq_left rfl] at e
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih (fun tr ↦ hG _) (fun σ' hσ' ↦ ?_) ?_
      · have e := hc σ' hσ'
        rwa [grindR_yq_cons, ite_eq_right h] at e
      · refine hσ.mono ?_
        rintro t ⟨h₁, h₂⟩
        simp only [h, Bool.false_eq_true, ↓reduceIte] at h₂
        exact ⟨h₁, h₂⟩

end leanSphincs.QuantumGame.Qrpm.Trial
