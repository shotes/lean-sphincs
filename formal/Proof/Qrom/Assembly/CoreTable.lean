module

public import Proof.Qrom.Assembly.CoreRuntime
public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Qrom.Decouple
public import Proof.Quantum.Games.Instances

@[expose] public section

/-! # The QROM games in runtime 1 with the honest graph table hardwired

`privateWin_eq_runtime1_graph`: for the actual profile, `Qrom.privateWin p b` is the average over
the private material and uniform values `v` of the active graph positions of the game program in
runtime 1 started with the cells of `Graph.Tg p P T` hardwired to `v`.

With Q1 (`Qrom.decouple`), for every adversary of the public games there is an `H`-only adversary
with the same direct budget whose runtime-1 mass bounds the public winning probability:
`romWin_le_runtime1`, `romAt_le_runtime1` (any finite input register, `enc` injective up to 842
bytes) and `romChoiceAt_le_runtime1` (coherent port choice, budget `2q`). No further hypothesis. -/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Private Compare QuantumBridge _root_.Quantum.Qrom Width
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (m₀ : M) (p : Profile)

/-- The runtime-1 mass of an `H`-only adversary with the honest graph table hardwired. -/
noncomputable def graphWin (b : Adversary OnlyH) : ℝ≥0∞ :=
  avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v : @Graph.Act p.params → DigestResponse ↦
    runtime1Win ((Graph.Tg p P T).toLazy.hwOf v) m₀ p b P T R

/-- **The private game is runtime 1 with the honest graph table hardwired.** -/
theorem privateWin_eq_runtime1_graph (b : Adversary OnlyH) :
    privateWin p b = graphWin m₀ p b :=
  privateWin_eq_runtime1_table (fun P T ↦ (Graph.Tg p P T).toLazy) m₀ p b

private theorem witness {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    ∃ x, avg f ≤ f x := by
  obtain ⟨x, h⟩ := Finite.exists_max f
  exact ⟨x, avg_le h⟩

variable {q : ℕ}

/-- **The public QROM game against runtime 1.** -/
theorem romWin_le_runtime1 {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧
      romWin p a ≤ (graphWin m₀ p b ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128) ^ 2 := by
  obtain ⟨x, hx⟩ := witness fun x ↦ privateWin p ((hideX x).compile a)
  refine ⟨_, bounded_hideX x ha, ?_⟩
  have h := (decouple p ha).trans (add_le_add (root_mono
    (hx.trans (privateWin_eq_runtime1_graph m₀ p _).le)) le_rfl)
  exact square_of_root.symm.le.trans (pow_le_pow_left' h 2)

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

/-- **Any finite input register.** -/
theorem romAt_le_runtime1 {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧
      romAt enc p a ≤ (graphWin m₀ p b ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128) ^ 2 := by
  obtain ⟨r, hr⟩ := exists_route enc hinj
  rw [romAt_eq_widen enc r hr]
  obtain ⟨h, hh⟩ := witness fun h ↦ avg fun x ↦ romWin p (widen r h x a)
  obtain ⟨x, hx⟩ := witness fun x ↦ romWin p (widen r h x a)
  obtain ⟨b, hb, hw⟩ := romWin_le_runtime1 m₀ p (bounded_widen r h x ha)
  exact ⟨b, hb, hh.trans (hx.trans hw)⟩

/-- **Coherent port choice**, at the doubled direct budget. -/
theorem romChoiceAt_le_runtime1 {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b (2 * q) p.limit ∧
      Choice.romChoiceAt enc p a ≤
        (graphWin m₀ p b ^ (2⁻¹ : ℝ) + 4 * ((2 * q : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ 2 := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_le_runtime1 m₀ p enc hinj ((Choice.compiler _ _).bounded ha)

end leanSphincs.QuantumGame.Qrom.Assembly
