module

public import Proof.Qrom.Simulate
public import Proof.Qrom.Tables
public import Proof.Quantum.Private.Replace
public import Proof.Quantum.Games.Hybrid
public import Proof.Quantum.Games.Range

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open Spec Private Compare QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

noncomputable def hop (q : ℕ) : ℝ≥0∞ := 2 * q * ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)

/-- Reindex by the disclosed slice first, then apply the pointwise estimate against one
and the same adversary for both direct ports. No nonadaptive split of the budget. -/
theorem hidden {Y V : Type} [Fintype Y] [Fintype V] [Nonempty Y] [Nonempty V]
    (A : Y → Action Ports) (h : Seed → Y → Honest) (g : V → Y → Honest)
    (fill : Seed → V → Y → Y) {a : Adversary Ports} {q s : ℕ} (ha : Bounded a q s)
    (law : ∀ k f, avg f = avg fun v ↦ avg fun y ↦ f (fill k v y))
    (fit : ∀ k v y, h k (fill k v y) = g v y)
    (support : ∀ v y i x, avg (fun k ↦ flag (A y i x ≠ A (fill k v y) i x)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹) :
    (avg fun y ↦ avg fun k ↦ win (A y) (h k y) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun y ↦ avg fun v ↦ win (A y) (g v y) a) ^ (2⁻¹ : ℝ) + hop q := by
  let W := fun k v y ↦ win (A (fill k v y)) (g v y) a
  have he (k) : (avg fun y ↦ win (A y) (h k y) a) = avg fun y ↦ avg fun v ↦ W k v y := by
    rw [law k, avg_comm]
    exact avg_congr fun y ↦ avg_congr fun v ↦ by rw [fit]
  rw [avg_comm, avg_congr he, avg_comm]
  refine avg_shift _ _ _ fun y ↦ ?_
  rw [avg_comm]
  exact avg_shift _ _ _ fun v ↦ compare_hidden (A y) (fun k ↦ A (fill k v y)) (g v y) ha
    (support v y)

theorem matchX (p : Profile) (s : Seed) (v : Option Slot → ExpansionResponse)
    (H : Digests) (X : Expansions) :
    Matches p s (romHashes address H (fillX p s v X)) (publicH H)
      (Pof (v none)) (Kof (v none)) (Kof (v none)) (Tof v) := by
  refine matches_expansion ?_ ?_ (fun _ ↦ rfl) (publicH_length H)
  · simp only [romHashes, Id.run, fillX_key]; exact keys_bytes _
  · intro i n _
    simp only [romHashes, Id.run, fillX_slot, Tof_toList]

/-- The short address is not assumed to be injective on unbounded byte lists. Extend
`fillH` off the reachable set in a way that makes non-PRF agreement literal. -/
noncomputable def masked (P : Word) (k : Seed) (w : Req → DigestResponse) (H : Digests) : Hash := fun x ↦
  if x.length = 112 then publicH (fillH P k w H) x else publicH H x

theorem middle_masked (p : Profile) (P : Word) (k : Seed) (w : Req → DigestResponse)
    (H : Digests) (T : Table) : middle p (publicH (fillH P k w H)) P k T =
      middle p (masked P k w H) P k T := by
  apply honest_agree p zeros (fun _ _ ↦ (length_resize ..).le)
  refine ⟨?_, fun _ _ _ _ ↦ rfl⟩
  intro x hx
  change publicH (fillH P k w H) x = masked P k w H x
  unfold masked
  split
  · rfl
  · rename_i hn
    have h : ∀ m, address x ≠ address (prfInput P k m) := fun m e ↦
      hn ((congrArg List.length (address_inj hx (by rw [length_prfInput]; decide) e)).trans
        (length_prfInput ..))
    rw [publicH, fillH_of_ne h]; rfl

theorem matchH (p : Profile) (P : Word) (k : Seed) (w : Req → DigestResponse)
    (H : Digests) (T : Table) : Matches p zeros (hashes (masked P k w H) P k T)
      (withBases (publicH H) (Rof w)) P k zeros T := by
  refine matches_bases p P k T _ (publicH_length H) (fun x hx ↦ ite_eq_right hx) ?_
  intro m
  rw [masked, ite_eq_left (length_prfInput ..), publicH, fillH_prf, Rof_toList]
  rfl

end leanSphincs.QuantumGame.Qrom
