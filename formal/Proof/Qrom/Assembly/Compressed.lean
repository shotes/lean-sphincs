module

public import Proof.Qrom.Assembly.Hidden
public import Proof.Quantum.StaticWave.Reduce
public import Proof.Quantum.Stopped.Costs

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private StaticWave Spec Stopped Compare QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {q : ℕ}

/-- All databases, disclosures, exemptions and selections start empty. Average over
starts before taking a square root, so that later comparison bounds can be joint. -/
noncomputable def emptyWin (b : Adversary OnlyH) : ℝ≥0∞ :=
  avg fun P ↦ avg fun R ↦ compressed p P R (∅, fun _ ↦ none) b

private theorem shift {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ≥0∞) (a b : ℝ≥0∞) :
    avg (fun i ↦ (f i ^ (2⁻¹ : ℝ) + a + b)^2) ≤ (avg f ^ (2⁻¹ : ℝ) + a + b)^2 := by
  have h := Costs.uavg_sq_add_le f (fun _ ↦ (a + b)^2)
  change avg (fun i ↦ (f i ^ (2⁻¹ : ℝ) + ((a+b)^2) ^ (2⁻¹ : ℝ))^2) ≤
    (avg f ^ (2⁻¹ : ℝ) + (avg fun _ : ι ↦ (a+b)^2) ^ (2⁻¹ : ℝ))^2 at h
  simpa only [avg_const, Grades.rpow_inv_two_sq, add_assoc] using h

theorem rankedWin_le_emptyWin {b : Adversary OnlyH} (hb : Bounded b q p.limit) :
    Graph.rankedWin p b ≤ (emptyWin p b ^ (2⁻¹ : ℝ) + 2 * q / 2^80 + (2^42)⁻¹)^2 := by
  let m : @Selector.Memory p.params := (∅, fun _ ↦ none)
  let f := fun P R ↦ compressed p P R m b
  refine (rankedWin_le_compressed p m hb).trans ?_
  exact (avg_mono fun P ↦ shift (f P) (2 * q / 2^80) (2^42)⁻¹).trans
    (shift (fun P ↦ avg (f P)) _ _)

noncomputable def comparison (q : ℕ) (b : Adversary OnlyH) : ℝ≥0∞ :=
  romReduction p q ((emptyWin p b ^ (2⁻¹ : ℝ) + 2 * q / 2^80 + (2^42)⁻¹)^2)

private theorem transfer {b : Adversary OnlyH} (hb : Bounded b q p.limit) :
    romReduction p q (Graph.rankedWin p b) ≤ comparison p q b := by
  unfold comparison romReduction
  exact pow_le_pow_left' (add_le_add (root_mono (add_le_add (add_le_add
    (rankedWin_le_emptyWin p hb) le_rfl) le_rfl)) le_rfl) 2

theorem romWin_to_emptyWin {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romWin p a ≤ comparison p q b := by
  obtain ⟨b,hb,h⟩ := romWin_to_rankedWin p ha
  exact ⟨b,hb,h.trans (transfer p hb)⟩

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

theorem romAt_to_emptyWin {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romAt enc p a ≤ comparison p q b := by
  obtain ⟨b,hb,h⟩ := romAt_to_rankedWin p enc hinj ha
  exact ⟨b,hb,h.trans (transfer p hb)⟩

theorem romChoiceAt_to_emptyWin {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b (2*q) p.limit ∧ Choice.romChoiceAt enc p a ≤
      comparison p (2*q) b := by
  obtain ⟨b,hb,h⟩ := romChoiceAt_to_rankedWin p enc hinj ha
  exact ⟨b,hb,h.trans (transfer p hb)⟩

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
