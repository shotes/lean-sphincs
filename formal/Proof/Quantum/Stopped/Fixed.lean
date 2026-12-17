module

public import Proof.Quantum.Stopped.Runtime
public import Proof.Quantum.Stopped.Scan
public import Proof.Quantum.Private.Lazy

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Engine

open Private Spec _root_.Quantum
open scoped ENNReal

variable {D Y V : Type} [DecidableEq D] (e : Engine D Y V)

theorem commit_self (s : State D Y V) (m : Req) (b : Base) :
    (e.commit s m (e.scan m b s.table)).table = s.table :=
  program_grindR_self e.hit s.table _

def answer (s : State D Y V) (m : Req) : Resp := (s.cache m).bind Ticket.answer

/-- Evaluate a prescribed log against the actual runtime. There is no assumption of a
successful request and no averaging over bases on a repeat. -/
noncomputable def check : State D Y V → Log → ℝ≥0∞
  | _, [] => 1
  | s, (m,r) :: l => e.fixed s m fun s' ↦ flag (answer s' m = r) * check s' l

theorem check_eq_lazy (f : D → Y) (decode : Word ≃ Base) (out : Req → Word → Resp)
    (h : ∀ m w, out m w = (e.scan m (decode w) f).answer) (l : Log) (s : State D Y V)
    (t : Req → Option Word) (hf : s.table = f)
    (ht : ∀ m, s.cache m = (t m).map fun w ↦ e.scan m (decode w) f) :
    e.check s l = lazyMemo out (fun _ ↦ 1) t l := by
  induction l generalizing s t with
  | nil => rw [check, lazyMemo_nil, avg_const]
  | cons p l ih =>
    obtain ⟨m, r⟩ := p
    rw [check, fixed, ht m]
    cases hm : t m with
    | some w =>
      rw [lazyMemo_hit out _ hm]
      have he : answer (repeatAt s m (e.scan m (decode w) f)) m = out m w := by
        simp only [answer, repeatAt, repeatLog, ht m, hm, Option.map_some, Option.bind_some, h]
      exact congrArg₂ (· * ·) (congrArg flag (congrArg (· = r) he))
        (ih (repeatAt s m _) t hf ht)
    | none =>
      rw [lazyMemo_miss out _ hm]
      refine (avg_equiv decode _).symm.trans (avg_congr fun w ↦ ?_)
      let u := e.commit s m (e.scan m (decode w) s.table)
      have hu : u.table = f := (e.commit_self s m _).trans hf
      have hr : answer u m = out m w := by
        simp only [answer, u, commit, insert, Function.update_self, Option.bind_some, h, hf]
      refine congrArg₂ (· * ·) (congrArg flag (congrArg (· = r) hr)) (ih u _ hu ?_)
      intro j
      by_cases hj : j = m
      · subst j; simp only [u, commit, insert, Function.update_self, hf, Option.map_some]
      · simp only [u, commit, insert, Function.update_of_ne hj, ht j]

/-- The bridge is pointwise in the public runtime and uses its actual quantum branch
weights, not an independence assumption on the adversary's choice of requests. -/
theorem detached_eq {I : Type} {Rg : I → QReg} (p : Profile) {H : Hash}
    (len : ∀ x, (H x).length = 32) (P : Word) (T : Table)
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg)
    (f : D → Y) (decode : Word ≃ Base)
    (h : ∀ m w, Private.reply p H P T m w = (e.scan m (decode w) f).answer) :
    avg (fun R ↦ winOf O (detached p H P T R) a) =
      let h₀ := detached p H P T (fun _ ↦ Vector.replicate 20 0)
      ∑' o, flag (h₀.verify o.1 = true ∧ QuantumGame.fresh o) * memoWeight O h₀.pk a o *
        e.check (start f) o.2 := by
  rw [detached_lazy p len P T O a]
  refine tsum_congr fun o ↦ ?_
  rw [e.check_eq_lazy f decode _ h o.2 (start f) (fun _ ↦ none) rfl (fun _ ↦ rfl)]

end leanSphincs.QuantumGame.Stopped.Engine
