module

public import Proof.Quantum.Private.Agreement
public import Proof.Quantum.Private.Memo

@[expose] public section

namespace leanSphincs.QuantumGame.Private

open Spec _root_.Quantum
open scoped ENNReal

def reply (p : Profile) (H : Hash) (P : Word) (T : Table) (m : Req) (w : Word) : Resp :=
  (detached p H P T (fun _ ↦ w)).sign m

/-- Both games use this same private interface. Only an uncached classical signing request
samples a base, with repeats (including failed signatures) constrained by the log. -/
theorem detached_lazy {I : Type} {Rg : I → QReg} (p : Profile) {H : Hash}
    (len : ∀ x, (H x).length = 32) (P : Word) (T : Table)
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) :
    avg (fun R ↦ winOf O (detached p H P T R) a) =
      let h := detached p H P T (fun _ ↦ Vector.replicate 20 0)
      ∑' o, flag (h.verify o.1 = true ∧ fresh o) * memoWeight O h.pk a o *
        lazyMemo (reply p H P T) (fun _ ↦ 1) (fun _ ↦ none) o.2 := by
  let S : Bases := fun _ ↦ Vector.replicate 20 0
  exact avg_winOf_const (h := detached p H P T) (f := reply p H P T)
    (fun R ↦ (detached_local p len P T R S).1)
    (fun R m ↦ (detached_local p len P T R (fun _ ↦ R m)).2.2 m rfl)
    (fun R ↦ (detached_local p len P T R S).2.1) O a

end leanSphincs.QuantumGame.Private
