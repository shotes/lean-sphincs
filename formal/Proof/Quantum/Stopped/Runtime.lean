module

public import Proof.Quantum.Stopped.Basic

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open Spec
open scoped ENNReal

/-- The post-search signer gets the accepted digest and randomizer, not the rejection tape.
It can still fail. Structural inputs are fixed by the surrounding game. -/
structure Engine (D Y V : Type) where
  profile : Profile
  addr : Req → Base → D
  hit : Y → Bool
  view : Y → V
  finish : Req → Base → Option (D × Y) → Resp

structure Ticket (D Y : Type) where
  base : Base
  trials : List (D × Y)
  answer : Resp

/-- Classical history. `seen` counts a kept view even if the subsequent signer failed;
this deliberately overestimates disclosures. The cache distinguishes no ticket from a
cached failure. Only `log` is given to the freshness test. -/
structure History (D Y V : Type) where
  cache : Req → Option (Ticket D Y)
  log : Log
  seen : Multiset V

structure State (D Y V : Type) extends History D Y V where
  table : D → Y

variable {D Y V : Type}

def start (f : D → Y) : State D Y V := ⟨⟨fun _ ↦ none, [], 0⟩, f⟩

def credit (s : Multiset V) : Option V → Multiset V
  | none => s
  | some v => v ::ₘ s

namespace Engine

variable (e : Engine D Y V)

def cells (m : Req) (b : Base) : List D := window (e.addr m) b (limit e.profile)

def ticket (m : Req) (b : Base) (tr : List (D × Y)) : Ticket D Y :=
  ⟨b, tr, e.finish m b (accepted e.hit tr)⟩

def scan (m : Req) (b : Base) (f : D → Y) : Ticket D Y :=
  e.ticket m b (grindR e.hit f (e.cells m b))

def gain (t : Ticket D Y) := kept e.hit e.view t.trials

def repeatLog (s : History D Y V) (m : Req) (t : Ticket D Y) : History D Y V :=
  {s with log := s.log ++ [(m, t.answer)]}

def repeatAt (s : State D Y V) (m : Req) (t : Ticket D Y) : State D Y V :=
  ⟨repeatLog s.toHistory m t, s.table⟩

def insert (s : History D Y V) (m : Req) (t : Ticket D Y) : History D Y V where
  cache := Function.update s.cache m (some t)
  log := s.log ++ [(m, t.answer)]
  seen := credit s.seen (e.gain t)

variable [DecidableEq D]

/-- Reveal the entire visited transcript before programming exactly those cells. -/
noncomputable def commit (s : State D Y V) (m : Req) (t : Ticket D Y) : State D Y V :=
  ⟨e.insert s.toHistory m t, program t.trials s.table⟩

/-- Runtime 1 reads the current table. Runtime 2 supplies independent fresh values for
this window. Both paths use the same stopping test and the same cache. -/
noncomputable def step (s : State D Y V) (m : Req) (b : Base) (read : D → Y) : State D Y V :=
  match s.cache m with
  | some t => repeatAt s m t
  | none => e.commit s m (e.scan m b read)

theorem step_cached (s : State D Y V) (m : Req) (b : Base) (f : D → Y) {t : Ticket D Y}
    (h : s.cache m = some t) : e.step s m b f = repeatAt s m t := by rw [step, h]

theorem step_new (s : State D Y V) (m : Req) (b : Base) (f : D → Y)
    (h : s.cache m = none) : e.step s m b f = e.commit s m (e.scan m b f) := by rw [step, h]

theorem step_charged (s : State D Y V) (m : Req) (b : Base) (f : D → Y) :
    (e.step s m b f).log.length = s.log.length + 1 := by
  cases h : s.cache m <;> simp [step, h, repeatAt, repeatLog, commit, insert]

theorem step_persists (s : State D Y V) (m : Req) (b : Base) (f : D → Y)
    {k : Req} {t : Ticket D Y} (h : s.cache k = some t) : (e.step s m b f).cache k = some t := by
  cases hm : s.cache m with
  | some u => rw [e.step_cached _ _ _ _ hm]; exact h
  | none =>
    have hk : k ≠ m := fun he ↦ by rw [he, hm] at h; contradiction
    simp only [e.step_new _ _ _ _ hm, commit, insert, Function.update_of_ne hk, h]

theorem automated (hp : e.profile = .automated) (ha : ∀ y, e.hit y = true)
    (m : Req) (b : Base) (f : D → Y) :
    e.scan m b f = ⟨b, [(e.addr m b, f (e.addr m b))],
      e.finish m b (some (e.addr m b, f (e.addr m b)))⟩ := by
  simp [scan, ticket, cells, hp, limit, window, List.range_one, grindR, accepted, ha]

theorem standard (hp : e.profile = .standard) (m : Req) (b : Base) :
    e.cells m b = window (e.addr m) b (2^20) := by rw [cells, hp, limit]

variable [Fintype D] [Fintype Y]

/-- A draw is internal. Cache hits execute neither the private sampler nor a table read. -/
noncomputable def fixed (s : State D Y V) (m : Req) (k : State D Y V → ℝ≥0∞) : ℝ≥0∞ :=
  match s.cache m with
  | some t => k (repeatAt s m t)
  | none => avg fun b ↦ k (e.commit s m (e.scan m b s.table))

noncomputable def fresh (s : State D Y V) (m : Req)
    (k : State D Y V → Option V → ℝ≥0∞) : ℝ≥0∞ :=
  match s.cache m with
  | some t => k (repeatAt s m t) none
  | none => avg fun b ↦ avg fun f ↦
    let t := e.scan m b f
    k (e.commit s m t) (e.gain t)

end Engine
end leanSphincs.QuantumGame.Stopped
