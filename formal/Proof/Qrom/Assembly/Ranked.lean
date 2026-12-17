module

public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Qrom.Assembly.Window
public import Proof.Quantum.Stopped.Joint
public import Proof.Quantum.StaticWave.Composition

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Graph

open Spec Private StaticWave Stopped QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) (P : Word) (T : Table)

/-- Draw the graph assignment first and fill only its addressed cells. -/
noncomputable def wired (v : @Act p.params → DigestResponse) (H : Digests) : Digests :=
  (Tg p P T).toLazy.fill v v H

theorem root_wired (v : @Act p.params → DigestResponse) (H : Digests) :
    root p (publicH (wired p P T v H)) P T = rootV p v := by
  rw [root_eq, wired, RankedTable.tab_fill]

theorem free_wired (v : @Act p.params → DigestResponse) (H : Digests) (z : Address)
    (hz : @posOf p.params z = none) : wired p P T v H z = H z := by
  exact (Tg p P T).fill_of_forall_ne (fun s ↦ (Tg p P T).cell_ne_of_addr_eq_none hz s v)

noncomputable def trials (v : @Act p.params → DigestResponse) (m : Req) (b : Base) :=
  window (fun r ↦ address (addr P.toList (rootV p v) m r)) b (limit p)

theorem trials_free (v : @Act p.params → DigestResponse) (m : Req) (b : Base) :
    ∀ z ∈ trials p P v m b, (Tg p P T).addr z = none := by
  let _ := p.params
  intro z hz
  obtain ⟨i, _, rfl⟩ := Diagonal.mem_window.mp hz
  have hr : (rootV p v).length = 20 := by
    rw [rootV, List.length_take, bytesLE_length 32 (out (v (@rootAct p.params)))]
    rfl
  exact window_free (parT (shakeOf P T) (decSeed zeros)) (otsT (shakeOf P T) (decSeed zeros))
    (ftsT (shakeOf P T) (decSeed zeros)) (surT (shakeOf P T) (decSeed zeros)) P _ hr m _

/-- A fixed request and starting base. The oracle, all visited rows and
the assignment determining the displayed root are observed jointly. -/
theorem joint (m : Req) (b : Base) (hit : DigestResponse → Bool)
    (g : (@Act p.params → DigestResponse) → List (Address × DigestResponse) → Digests → ℝ≥0∞) :
    avg (fun H ↦ g ((Tg p P T).tab H)
        (grindR hit H (trials p P ((Tg p P T).tab H) m b)) H) =
      avg fun v ↦ avg fun f ↦ avg fun u ↦
        let tr := grindR hit f (trials p P v m b)
        g v tr (program tr (wired p P T v u)) :=
  (Tg p P T).avg_tab_grindR (fun v ↦ trials p P v m b)
    (fun v ↦ trials_free p P T v m b) hit g

theorem ranked_law (g : Digests → ℝ≥0∞) :
    avg g = avg fun v ↦ avg fun H ↦ g (wired p P T v H) := by
  let _ := p.params
  exact avg_tab_joint (parT (shakeOf P T) (decSeed zeros)) (otsT (shakeOf P T) (decSeed zeros))
    (ftsT (shakeOf P T) (decSeed zeros)) (surT (shakeOf P T) (decSeed zeros)) (fun _ H ↦ g H)

noncomputable def ranked (b : Adversary OnlyH) : ℝ≥0∞ :=
  avg fun P ↦ avg fun T ↦ avg fun v ↦ avg fun H ↦ avg fun R : Bases ↦
    let G := wired p P T v H
    classifiedMass p P T R (unitaryOracle (hAct G)) b (publicH G)

/-- Exact for the actual logged event with both search cutoffs. No
conditioning on the accepted trial and no inverse acceptance loss. -/
theorem events_eq_ranked (b : Adversary OnlyH) : qromEvents p b = ranked p b := by
  unfold qromEvents ranked
  rw [avg_comm]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  exact avg_congr fun T ↦ ranked_law p P T fun H ↦ avg fun R : Bases ↦
    classifiedMass p P T R (unitaryOracle (hAct H)) b (publicH H)

theorem event_bound (h : ∀ q ≤ 2 ^ 65, ∀ b : Adversary OnlyH, Bounded b q p.limit →
    ranked p b ≤ Curves.beforeStatic (Curves.Qrom.budget p q) ((2 ^ 71)⁻¹)) : RomEventBound p := by
  intro q hq b hb
  rw [events_eq_ranked]
  exact h q hq b hb

end leanSphincs.QuantumGame.Qrom.Graph
