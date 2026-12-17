module

public import Proof.Quantum.Results.Pack

/-! # Freshness and signing budgets on a single run

Reassociating a signing entry preserves the exact replay test and the number of attempts
for the forged user. The transcript length counts all attempts, including failed ones.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

/-- Use the game's abstract message and signature equality tests for transcript membership. -/
def freshAnswer {M S : Type} [DecidableEq M] [DecidableEq S]
    (f : Fin n × M × S) (log : Model.Quantum.SigningLog n M S) : Bool :=
  decide (((f.1, f.2.1), some f.2.2) ∉ log)

/-- Evaluate the model's forgery test and counters on the recorded run. -/
def judge (h : Multi.Honest n) (r : Run n) : Model.Quantum.GameResult :=
  ⟨(h r.1.1).verify r.1.2 && freshAnswer r.1 r.2.1,
    fun kind ↦ match kind with
      | .direct => r.2.2
      | .sign => r.2.1.length
      | .signTarget => r.2.1.countP fun entry ↦ decide (entry.1.1 = r.1.1)⟩

private theorem won_iff (h : Multi.Honest n) (r : Run n) :
    (judge h r).won = true ↔ Multi.wins h (Multi.resultOutput (pack r)) := by
  simp only [judge, freshAnswer, Bool.and_eq_true, decide_eq_true_iff, Multi.wins, Multi.resultOutput, pack]
  exact and_congr Iff.rfl (not_congr (List.mem_map_of_injective
    (Equiv.prodAssoc (Fin n) Req Resp).injective (l := r.2.1)
    (a := ((r.1.1, r.1.2.1), some r.1.2.2))).symm)

private theorem userCount_pack (h : Multi.Honest n) (r : Run n) :
    Multi.userCount (pack r).1.1.1 (pack r) = (judge h r).counts .signTarget := by
  rw [Multi.userCount, ← List.countP_eq_length_filter, pack, List.countP_map]
  rfl

/-- With one user, every signing attempt is for the target, including failed requests. -/
theorem signTarget_one (h : Multi.Honest 1) (r : Run 1) :
    (judge h r).counts .signTarget = (judge h r).counts .sign := by
  simp only [judge, List.countP_eq_length_filter]
  rw [List.filter_eq_self.2 fun e _ ↦ decide_eq_true (Subsingleton.elim e.1.1 r.1.1)]

/-- Both games count all attempts toward `B` and only the forged user's attempts toward `s`. -/
theorem test_iff (h : Multi.Honest n) (s B q : ℕ) (r : Run n) :
    ((judge h r).won = true ∧ (judge h r).counts .direct ≤ q ∧
      (judge h r).counts .sign ≤ B ∧ (judge h r).counts .signTarget ≤ s) ↔
    Multi.winsWithin h q B s (pack r) := by
  rw [won_iff, Multi.winsWithin, userCount_pack h]
  rfl

end leanSphincs.QuantumGame.ModelBridge
