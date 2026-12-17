module

public import Proof.Qrpm.Assembly.JudgeHeld
public import Proof.Qrpm.Assembly.JudgeWindow
public import Proof.Quantum.StaticWave.Classified

@[expose] public section

/-!
# A held acceptance of the judge is a classified win in the shadow world

The judge verifies against `judgeKey p P y = P ‖ rootBytes p y`. In the shadow world, the frozen
register `F = shadowF π p P T y f` over the live databases `D` (`shadowKeys F D`), this is
the key of the private party `detached` at the shadow world's Keccak-256 (`GraphLabels.keyProg_pk`).

* `detached_pk_shadow`: the key of `detached` at the shadow world is `judgeKey p P y`.
* `judge_wins_shadow`: a physical register `W ⊆ F` with live databases free on the hidden rows,
  on which the held verifier accepts a fresh forgery, is a win of `detached` at the shadow world.
* `judge_classified_shadow`: with the transcript realized by that party (`LogFits`), the win is
  C1-classified (`StaticWave.classified`: C1's `Event` at the shadow world's Keccak-256).
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Shadow Spec Private Stopped
  Paths GraphLabels GraphRuntime.Staged.Pruning

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)

/-- The full frozen register of the material. -/
noncomputable abbrev shadowF (f : JointKey) : DbReg X Z := @frozen p.params (material p P T) π y f

/-- The Keccak permutation of the shadow world. -/
def shadowPerm (F D : DbReg X Z) : Permutation := toKeccak (spongePerm (shadowKeys F D) π)

/-- **The private party's key in the shadow world is the judge's key.** -/
theorem detached_pk_shadow {f : JointKey} (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    (D : DbReg X Z) :
    (detached p (publicH (shadowPerm π (shadowF π p P T y f) D)) P T zeroBases).pk =
      judgeKey p P y := by
  have h := keyProg_pk p P T π y hf (DbReg.toDbs D).fill
  rw [keyProg, eval_keygen] at h
  exact h

/-- **A held acceptance of a fresh forgery is a win in the shadow world.** -/
theorem judge_wins_shadow {f : JointKey} (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    {W D : DbReg X Z} (hs : Shadow.Sub W (shadowF π p P T y f))
    (hc : NoContact (shadowF π p P T y f) W D) {o : Output}
    (hacc : heldEval π (hwView W D) (verifyProg P T (judgeKey p P y) o.1) = some true)
    (hfresh : fresh o) :
    wins (detached p (publicH (shadowPerm π (shadowF π p P T y f) D)) P T zeroBases)
      o := by
  have hpk := detached_pk_shadow π p P T y hf D
  refine ⟨?_, hfresh⟩
  unfold detached middle honest at hpk ⊢
  dsimp only at hpk ⊢
  rw [hpk]
  exact verifyProg_shadow hs hc P T _ o.1 hacc

/-- **A held acceptance of a fresh forgery with a realized transcript is C1-classified** in the
shadow world. -/
theorem judge_classified_shadow {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    {W D : DbReg X Z} (hs : Shadow.Sub W (shadowF π p P T y f))
    (hc : NoContact (shadowF π p P T y f) W D) {o : Output}
    (hacc : heldEval π (hwView W D) (verifyProg P T (judgeKey p P y) o.1) = some true)
    (hfresh : fresh o)
    (hlog : LogFits (detached p (publicH (shadowPerm π (shadowF π p P T y f) D)) P T
      zeroBases).sign o.2) :
    StaticWave.classified p (publicH (shadowPerm π (shadowF π p P T y f) D)) P T
      zeroBases o :=
  StaticWave.detached_classified p P T zeroBases (publicH_length _) hlog
    (judge_wins_shadow π p P T y hf hs hc hacc hfresh)

end leanSphincs.QuantumGame.Qrpm.Judge

end
