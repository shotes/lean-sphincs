module

public import Proof.Qrpm.Assembly.Prior
public import Proof.Qrpm.Assembly.LoadSelf
public import Proof.Quantum.StaticWave.Translated

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Stopped Stopped.Grades _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))

def aliasLabels (m : Req) : Finset Lab :=
  (selfBad P root k k' π m).image (Prod.mk m)

def cell (d : Lab) := capCell k k' π (hmIn P root d)

def translate (d : Lab) : X ≃ X := Equiv.addLeft (rateOut k π (hmIn P root d))

private theorem aliased_of_eq {B C : Type} [Fintype B] [DecidableEq B] [DecidableEq C]
    (f : B → C) {a b : B} (hab : a ≠ b) (h : f a = f b) : a ∈ selfAliased f :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, Ne.symm hab, h.symm⟩

/-- A collision with a different message is not a self-alias. Prior records
handle those. Within this window each fresh sample maps to a distinct cell. -/
theorem cell_inj {m : Req} {b : Base} {L : ℕ}
    (hoff : ∀ d ∈ window (Prod.mk m) b L, d ∉ aliasLabels P root k k' π m) :
    Set.InjOn (cell P root k k' π) {d | d ∈ window (Prod.mk m) b L} := by
  rintro d hd e he h
  obtain ⟨i, hi, rfl⟩ := Diagonal.mem_window.mp hd
  obtain ⟨j, _, rfl⟩ := Diagonal.mem_window.mp he
  by_contra hne
  refine hoff _ (Diagonal.mem_window.mpr ⟨i, hi, rfl⟩) (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
  exact aliased_of_eq (selfCell P root k k' π m) (b := b + BitVec.ofNat 160 j)
    (fun h' ↦ hne (congrArg (Prod.mk m) h')) h

/-- Joint law of the physical `h` table and the full stopped trajectory of
translated Keccak rates, for each fixed window not meeting a self-alias. -/
theorem program_window {m : Req} {b : Base} {L : ℕ}
    (hoff : ∀ d ∈ window (Prod.mk m) b L, d ∉ aliasLabels P root k k' π m)
    (hit : X → Bool) (g : List (Lab × X) → (Z → X) → ℝ≥0∞) :
    let ds := window (Prod.mk m) b L
    avg (fun h : Z → X ↦ g (grindR hit (fun d ↦ translate P root k π d
      (h (cell P root k k' π d))) ds) h) =
    avg fun u : Lab → X ↦ avg fun v : Z → X ↦
      g (grindR hit u ds)
        (program (physical (cell P root k k' π) (translate P root k π) (grindR hit u ds)) v) :=
  avg_translated_program hit (window (Prod.mk m) b L) (cell P root k k' π)
    (translate P root k π) (cell_inj P root k k' π hoff) g

/-- One charge for all three prior lookups, previous programs and self-aliases. -/
theorem prior_window (p : Profile) {α : Type} [Fintype α] (m : α → Req) (D W : α → DbReg X Z)
    (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (ha : SelfLoad36 P root k k' π)
    {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (hsize : ∀ a, 0 < (σ a a).re → size (D a) + size (W a) ≤ 6*q + K) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π (D a) ∪
        touched P root k k' π (W a) ∪ aliasLabels P root k k' π (m a),
        d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re := by
  refine prior p m D W _ hp hr hs hk hσ hsize fun a _ ↦ ?_
  exact Finset.card_image_le.trans ((ha (m a)).trans (by decide))

end leanSphincs.QuantumGame.Qrpm.Load
