module

public import Proof.Qrpm.Assembly.JudgeHeld
public import Proof.Qrpm.Assembly.JudgeNatural
public import Proof.Qrom.Assembly.VerifyNoPrf

@[expose] public section

/-!
# Byte calls of a held run

A program of byte calls `c : Prog Bytes Bytes α` is run on the permutation by substituting each call
`x` with a permutation program `g x` (`subst g`, a map of monads: `natural_subst`).

* `heldEval_bind`: the held run of a sequence is the sequence of the held runs.
* `ByteCalls ψ c`: the byte inputs `c` calls along its run with the answers `ψ`.
* `held_byteCalls`: if the substituted program runs held on the view `V` (`heldEval`) and `ψ x` is
  the actual answer of `g x` at a total `t` agreeing with `V`, then every byte input `x` that `c`
  calls along its run with the answers `ψ` has a held run of `g x`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Spec Private Stopped

/-- Substitute every call `x` of `c` by the program `g x`. -/
def subst {Q A Q' A' : Type} (g : Q → Prog Q' A' A) {α : Type} : Prog Q A α → Prog Q' A' α
  | .pure a => .pure a
  | .call x k => g x >>= fun y ↦ subst g (k y)

theorem subst_bind {Q A Q' A' : Type} (g : Q → Prog Q' A' A) {α β : Type} (c : Prog Q A α)
    (f : α → Prog Q A β) : subst g (c >>= f) = subst g c >>= fun a ↦ subst g (f a) := by
  induction c with
  | pure a => rfl
  | call x k ih =>
    show g x >>= (fun y ↦ subst g ((k y).bind f)) = (g x >>= fun y ↦ subst g (k y)) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

/-- **Substitution is a map of monads.** -/
theorem natural_subst {Q A Q' A' : Type} (g : Q → Prog Q' A' A) :
    Natural (fun α (c : Prog Q A α) ↦ subst g c) :=
  ⟨fun _ ↦ rfl, fun c f ↦ subst_bind g c f⟩

/-- The byte inputs `c` calls along its run with the answers `ψ`. -/
def ByteCalls {Q A : Type} (ψ : Q → A) {α : Type} : Prog Q A α → Q → Prop
  | .pure _, _ => False
  | .call x k, z => z = x ∨ ByteCalls ψ (k (ψ x)) z

theorem heldEval_bind {α β : Type} (π : Equiv.Perm (X × Z)) (V : DbReg X Z) (p : PermProg α)
    (f : α → PermProg β) :
    heldEval π V (p >>= f) = (heldEval π V p).bind fun a ↦ heldEval π V (f a) := by
  induction p with
  | pure a => rfl
  | call x k ih =>
    show (heldStep π V (keccakStateEquiv x)).bind (fun s ↦ heldEval π V ((k _).bind f)) = _
    simp only [heldEval, Option.bind_assoc]
    exact congrArg _ (funext fun s ↦ ih _)

/-- **Every byte call of a held run is held.** -/
theorem held_byteCalls {α : Type} {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) (g : Bytes → PermProg Bytes) (ψ : Bytes → Bytes)
    (hψ : ∀ x, (g x).eval (toKeccak (spongePerm t π)) = ψ x) :
    ∀ (c : Prog Bytes Bytes α) {a : α}, heldEval π V (subst g c) = some a →
      ∀ x, ByteCalls ψ c x → ∃ b, heldEval π V (g x) = some b
  | .pure _, _, _, _, h => h.elim
  | .call y k, a, h, x, hx => by
    change heldEval π V (g y >>= fun b ↦ subst g (k b)) = some a at h
    rw [heldEval_bind] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    have e : b = ψ y := (heldEval_eval ht (g y) hb).symm.trans (hψ y)
    subst e
    rcases hx with rfl | hx
    · exact ⟨_, hb⟩
    · exact held_byteCalls ht g ψ hψ (k (ψ y)) h x hx

/-! ## The verifier as byte calls -/

/-- The byte-call hashes: one call per Keccak-256 input; SHAKE256 is never called by the
verifier. -/
def byteHashes : Hashes (Prog Bytes Bytes) where
  keccak256 x := Prog.query x
  shake256 _ _ := Pure.pure []

theorem retAll_keccakProg (x : Bytes) :
    Qrom.Assembly.Staged.RetAll (keccakProg x >>= fun y ↦ Prog.pure y) fun y ↦ N ≤ y.length := by
  rw [show (keccakProg x >>= fun y ↦ Prog.pure y) = keccakProg x from bind_pure _]
  unfold keccakProg
  generalize Keccak.keccak256With Prog.query x = q
  induction q with
  | pure d =>
    show N ≤ (Keccak.digestBytes d).length
    rw [Keccak.digestBytes, List.length_flatMap]
    simp [Keccak.wordBytes, N]
  | call q k ih => exact ih

/-- **The verifier program is the byte-call verifier with each call run as Keccak-256.** -/
theorem verifyProg_eq_subst (P : Word) (T : Table) (pk : Bytes) (f : QuantumGame.F) :
    verifyProg P T pk f = subst keccakProg (Gen.verify byteHashes pk f.1.toList f.2) := by
  have e : ∀ x : Bytes, x.length ≠ 112 →
      (hashesP zeroBases P T).keccak256 x = keccakProg x >>= fun y ↦ Prog.pure y := fun x hx ↦ by
    show (if hx : x.length = 112 then _ else keccakProg x) = _
    rw [dite_eq_right_iff.2 fun h ↦ absurd h hx]
    exact (bind_pure _).symm
  refine (Qrom.Assembly.Staged.same_verify (hashesP zeroBases P T)
    (mapN (fun _ c ↦ subst keccakProg c) byteHashes)
    (fun x hx ↦ ⟨e x hx, (e x hx) ▸ retAll_keccakProg x⟩)
    pk f.1.toList f.2).1.trans (natural_verify (natural_subst keccakProg) byteHashes _ _ _).symm

/-- **Every byte call of a held verifier acceptance has a held Keccak-256 run.** -/
theorem held_verify_calls {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) (P : Word) (T : Table) (pk : Bytes) (f : QuantumGame.F) {a : Bool}
    (h : heldEval π V (verifyProg P T pk f) = some a) (x : Bytes)
    (hx : ByteCalls (fun x ↦ (keccakProg x).eval (toKeccak (spongePerm t π)))
      (Gen.verify byteHashes pk f.1.toList f.2) x) :
    ∃ b, heldEval π V (keccakProg x) = some b := by
  rw [verifyProg_eq_subst] at h
  exact held_byteCalls ht keccakProg _ (fun _ ↦ rfl) _ h x hx

end leanSphincs.QuantumGame.Qrpm.Judge

end
