module

public import Proof.Quantum.Games.Orthogonal
public import Proof.Quantum.Width.Rom
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Budget.Game

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec QuantumBridge _root_.Quantum.Qrom Width
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The private simulation is a distribution of adversaries, indexed only by the two
private tables. In particular it does not depend on the sampled public functions or key. -/
theorem romAt_eq_widen (enc : Bytes → D) (r : D ↪ Address ⊕ D)
    (hr : ∀ m : Bytes, m.length ≤ 842 → r (enc m) = .inl (address m))
    (p : Profile) (a : Adversary (romReg D)) :
    romAt enc p a = avg fun h ↦ avg fun x ↦ romWin p (widen r h x a) := by
  rw [romAt_route enc r hr]
  simp only [romWin, romAt, hashScheme_eq]
  refine avg_congr fun h ↦ avg_congr fun x ↦ avg_congr fun H ↦ avg_congr fun X ↦
    avg_congr fun s ↦ ?_
  exact (win_widen r H X h x _ a).symm

theorem romAt_le (enc : Bytes → D) (hinj : Set.InjOn enc {m | m.length ≤ 842})
    {p : Profile} {q s : ℕ} {ε : ℝ≥0∞} {a : Adversary (romReg D)}
    (inner : ∀ b, Bounded b q s → romWin p b ≤ ε) (ha : Bounded a q s) :
    romAt enc p a ≤ ε := by
  obtain ⟨r, hr⟩ := exists_route enc hinj
  rw [romAt_eq_widen enc r hr]
  exact avg_le fun h ↦ avg_le fun x ↦ inner _ (bounded_widen r h x ha)

/-- Security for any finite input register. Points that honest code never uses remain
independently queryable in superposition; only honest encodings need be injective. -/
theorem secure_romAt (enc : Bytes → D) (hinj : Set.InjOn enc {m | m.length ≤ 842})
    {p : Profile} {bound : ℕ → ℝ≥0∞}
    (inner : ∀ q b, Bounded b q p.limit → romWin p b ≤ bound q) :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc p) p.limit bound := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  rw [sampledWin_qrom]
  exact romAt_le enc hinj (inner q) ha

end leanSphincs.QuantumGame
