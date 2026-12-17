module

public import Proof.Quantum.Stopped.Runtime
public import Proof.Quantum.Expectation.Stream

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open scoped ENNReal

variable {D Y V W : Type}

/-- A classical cut immediately before sampling the next private base. `W` can contain
an arbitrary residual quantum state. The next request may depend even on the entire
past transcript and programmed table, never on future private draws. Missing mass aborts. -/
structure Policy (D Y V W : Type) where
  next : State D Y V → W → Option (Req × W) → ℝ≥0∞
  mass : ∀ s w, ∑' a, next s w a ≤ 1

namespace Engine

variable (e : Engine D Y V) [DecidableEq D] [Fintype D] [Fintype Y] [Nonempty Y]
  [Fintype V] [Nonempty V]

/-- The accepted view is uniform conditional on success; failures get an independent
unused view. No independence from the *rest of the same reply* is required. -/
def Balanced : Prop := ∀ m b (g : V → ℝ≥0∞),
  (avg fun f ↦ avg fun z ↦ g ((e.gain (e.scan m b f)).getD z)) = avg g

noncomputable def draw (s : State D Y V) (m : Req) (k : State D Y V → V → ℝ≥0∞) :=
  e.fresh s m fun s' a ↦ avg fun z ↦ k s' (a.getD z)

theorem draw_le (he : e.Balanced) (s : State D Y V) (m : Req)
    {k : State D Y V → V → ℝ≥0∞} {g : V → ℝ≥0∞}
    (h : ∀ s' v, s'.seen ≤ v ::ₘ s.seen → k s' v ≤ g v) : e.draw s m k ≤ avg g := by
  unfold draw fresh
  cases hm : s.cache m with
  | some t => exact avg_mono fun v ↦ h _ v (Multiset.le_cons_self _ _)
  | none =>
    refine avg_le fun b ↦ le_trans ?_ (he m b g).le
    refine avg_mono fun f ↦ avg_mono fun z ↦ h _ _ ?_
    change credit s.seen (e.gain (e.scan m b f)) ≤ _
    cases e.gain (e.scan m b f) with
    | none => exact Multiset.le_cons_self _ _
    | some => exact le_rfl

/-- Actual adaptive interaction, without the padding stream. Stop, cache hit and
exhaustion are distinct branches. The counter is the *request* budget. -/
noncomputable def run (a : Policy D Y V W) (k : State D Y V → W → ℝ≥0∞) :
    ℕ → State D Y V → W → ℝ≥0∞
  | 0, s, w => k s w
  | n+1, s, w => ∑' r, a.next s w r * match r with
    | none => k s w
    | some (m,w') => e.fresh s m fun s' _ ↦ run a k n s' w'

/-- Add one stream coordinate per budget slot. The adversary has no access to padding.
The final test can depend jointly on the history, residual state and whole stream. -/
noncomputable def coupled (a : Policy D Y V W) :
    (n : ℕ) → State D Y V → W → (State D Y V → W → (Fin n → V) → ℝ≥0∞) → ℝ≥0∞
  | 0, s, w, k => avg (k s w)
  | n+1, s, w, k => ∑' r, a.next s w r * match r with
    | none => avg (k s w)
    | some (m,w') => e.draw s m fun s' v ↦
        coupled a n s' w' fun t x vs ↦ k t x (Fin.cons v vs)

theorem erase (a : Policy D Y V W) (k : State D Y V → W → ℝ≥0∞) (n : ℕ)
    (s : State D Y V) (w : W) : e.coupled a n s w (fun t x _ ↦ k t x) = e.run a k n s w := by
  induction n generalizing s w with
  | zero => rw [coupled, run, avg_const]
  | succ n ih =>
    rw [coupled, run]
    refine tsum_congr fun r ↦ congrArg (a.next s w r * ·) ?_
    rcases r with _ | ⟨m,w'⟩
    · exact avg_const _
    · exact congrArg (e.fresh s m) (funext fun s' ↦ funext fun _ ↦
        (avg_const (T := V) _).trans (ih s' w'))

theorem avg_cons (n : ℕ) (g : (Fin (n+1) → V) → ℝ≥0∞) :
    avg g = avg fun v ↦ avg fun t : Fin n → V ↦ g (Fin.cons v t) := by
  let u : V × (Fin n → V) ≃ (Fin (n+1) → V) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun s ↦ (s 0, Fin.tail s), by intro p; simp,
      fun s ↦ Fin.cons_self_tail s⟩
  rw [← avg_equiv u g, avg_prod]; rfl

/-- Joint domination, not conditioning on success or the adversary's stop time. -/
theorem coupled_le (he : e.Balanced) (a : Policy D Y V W) (n : ℕ) (s : State D Y V) (w : W)
    (k : State D Y V → W → (Fin n → V) → ℝ≥0∞) (g : (Fin n → V) → ℝ≥0∞)
    (h : ∀ t x vs, t.seen ≤ (List.ofFn vs : Multiset V) + s.seen → k t x vs ≤ g vs) :
    e.coupled a n s w k ≤ avg g := by
  induction n generalizing s w with
  | zero => rw [coupled]; exact avg_mono fun vs ↦ h _ _ vs (by simp)
  | succ n ih =>
    have stop : avg (k s w) ≤ avg g := avg_mono fun vs ↦ h _ _ vs (by simp)
    have go (m : Req) (w' : W) : (e.draw s m fun s' v ↦ e.coupled a n s' w'
        fun t x vs ↦ k t x (Fin.cons v vs)) ≤ avg g := by
      rw [avg_cons]
      refine e.draw_le he s m fun s' v hv ↦ ih s' w' _ _ fun t x vs ht ↦ h t x _ ?_
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      change t.seen ≤ v ::ₘ (List.ofFn vs : Multiset V) + s.seen
      rw [Multiset.cons_add, ← Multiset.add_cons]
      exact ht.trans (add_le_add le_rfl hv)
    rw [coupled]
    refine le_trans (b := ∑' r, a.next s w r * avg g) (tsum_le_tsum fun r ↦ ?_) ?_
    · refine mul_le_mul_right ?_ _
      rcases r with _ | ⟨m,w'⟩
      · exact stop
      · exact go m w'
    · rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left (a.mass s w) _).trans_eq (one_mul _)

theorem run_le (he : e.Balanced) (a : Policy D Y V W) (n : ℕ) (f : D → Y) (w : W)
    (g : Multiset V → ℝ≥0∞) (hg : Monotone g) :
    e.run a (fun t _ ↦ g t.seen) n (start f) w ≤ avg fun vs : Fin n → V ↦ g (List.ofFn vs) := by
  rw [← erase]
  refine e.coupled_le he a n _ _ _ _ fun t _ vs ht ↦ hg ?_
  simpa [start] using ht

end Engine
end leanSphincs.QuantumGame.Stopped
