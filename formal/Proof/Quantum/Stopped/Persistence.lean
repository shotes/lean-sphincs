module

public import Proof.Quantum.Stopped.Fixed

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Engine

variable {D Y V : Type} (e : Engine D Y V)

/-- Separation is across messages, not across queries to one message. -/
def Separate : Prop := ∀ m k x y, e.addr m x = e.addr k y → m = k

structure Valid (s : State D Y V) : Prop where
  replay : ∀ m t, s.cache m = some t → e.scan m t.base s.table = t
  logged : ∀ m r, (m,r) ∈ s.log → ∃ t, s.cache m = some t ∧ t.answer = r
  recorded : ∀ m t, s.cache m = some t → (m,t.answer) ∈ s.log
  covered : ∀ m t v, s.cache m = some t → e.gain t = some v → v ∈ s.seen

theorem valid_start (f : D → Y) : e.Valid (start f) := by
  constructor <;> simp [start]

theorem cells_separate (hs : e.Separate) {m k : Req} (hne : m ≠ k) (b c : Base)
    {d : D} (hd : d ∈ e.cells m b) : d ∉ e.cells k c := by
  intro hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
  obtain ⟨j, _, he⟩ := List.mem_map.1 hk
  exact hne (hs _ _ _ _ he.symm)

variable [DecidableEq D]

theorem scan_program (m : Req) (b : Base) (f u : D → Y) :
    e.scan m b (program (e.scan m b f).trials u) = e.scan m b f := by
  exact congrArg (e.ticket m b) (grindR_program e.hit f (e.cells m b) u)

theorem other (hs : e.Separate) {m k : Req} (hne : m ≠ k) (b c : Base) (f u : D → Y)
    {d : D} (hd : d ∈ e.cells k c) : program (e.scan m b f).trials u d = u d := by
  refine program_of_not_mem (fun hv ↦ ?_) _
  exact e.cells_separate hs hne.symm c b hd ((keys_grindR_prefix _ _ _).subset hv)

theorem scan_other (hs : e.Separate) {m k : Req} (hne : m ≠ k) (b c : Base) (f u : D → Y) :
    e.scan k c (program (e.scan m b f).trials u) = e.scan k c u := by
  have eq := grindR_eq_of_agree e.hit u (ds := e.cells k c)
    (g := program (e.scan m b f).trials u) fun _ hd ↦
      e.other hs hne b c f u ((keys_grindR_prefix _ _ _).subset hd)
  unfold scan at eq ⊢
  simp only [eq]

theorem credit_mono (s : Multiset V) (o : Option V) : s ≤ credit s o := by
  cases o with
  | none => exact le_rfl
  | some => exact Multiset.le_cons_self _ _

theorem seen_mono (s : State D Y V) (m : Req) (b : Base) (f : D → Y) :
    s.seen ≤ (e.step s m b f).seen := by
  cases hm : s.cache m with
  | some => rw [e.step_cached _ _ _ _ hm]; exact le_rfl
  | none => rw [e.step_new _ _ _ _ hm]; exact credit_mono _ _

/-- Every cached trajectory, including its rejected prefix, can still be read back
from the current table after any number of later calls. -/
theorem valid_step (hs : e.Separate) (s : State D Y V) (h : e.Valid s)
    (m : Req) (b : Base) (f : D → Y) : e.Valid (e.step s m b f) := by
  cases hm : s.cache m with
  | some t =>
    rw [e.step_cached _ _ _ _ hm]
    refine ⟨h.replay, ?_, fun k u hu ↦ List.mem_append_left _ (h.recorded k u hu), h.covered⟩
    intro k r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.logged k r hr
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hr)
      exact ⟨_,hm,rfl⟩
  | none =>
    rw [e.step_new _ _ _ _ hm]
    let t := e.scan m b f
    have old {k : Req} {u : Ticket D Y} (hu : s.cache k = some u) :
        (e.commit s m t).cache k = some u := by
      rw [← e.step_new s m b f hm]
      exact e.step_persists _ _ _ _ hu
    constructor
    · intro k u hu
      by_cases hk : k = m
      · subst k
        simp only [commit, insert, Function.update_self, Option.some.injEq] at hu
        subst u; exact e.scan_program _ _ _ _
      · simp only [commit, insert, Function.update_of_ne hk] at hu
        exact (e.scan_other hs (Ne.symm hk) b u.base f s.table).trans (h.replay k u hu)
    · intro k r hr
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨u, hu, rfl⟩ := h.logged k r hr
        exact ⟨_,old hu,rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hr)
        exact ⟨_,Function.update_self ..,rfl⟩
    · intro k u hu
      by_cases hk : k = m
      · subst k
        simp only [commit, insert, Function.update_self, Option.some.injEq] at hu
        subst u; exact List.mem_append_right _ List.mem_cons_self
      · simp only [commit, insert, Function.update_of_ne hk] at hu
        exact List.mem_append_left _ (h.recorded k u hu)
    · intro k u v hu hv
      by_cases hk : k = m
      · subst k
        simp only [commit, insert, Function.update_self, Option.some.injEq] at hu
        subst u; simp [commit, insert, hv, credit]
      · simp only [commit, insert, Function.update_of_ne hk] at hu
        exact Multiset.mem_of_le (credit_mono _ _) (h.covered k u v hu hv)

theorem answer_log {s : State D Y V} (h : e.Valid s) {m : Req} {r : Resp} (hr : (m,r) ∈ s.log) :
    answer s m = r := by
  obtain ⟨t, ht, rfl⟩ := h.logged m r hr
  simp [answer, ht]

/-- Freshness tests the exact signature bytes, not the message or its decoded contents. -/
theorem changed {s : State D Y V} (h : e.Valid s) {m : Req} {r : Resp} (hr : (m,r) ∈ s.log)
    (sig : Spec.Bytes) (hne : some sig ≠ r) : QuantumGame.fresh ((m,sig),s.log) := by
  intro hs
  exact hne ((e.answer_log h hs).symm.trans (e.answer_log h hr))

end leanSphincs.QuantumGame.Stopped.Engine
