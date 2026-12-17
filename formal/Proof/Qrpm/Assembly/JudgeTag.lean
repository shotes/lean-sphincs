module

public import Proof.Qrpm.Assembly.JudgeCore
public import Proof.Qrpm.Assembly.RecordGame

@[expose] public section

/-!
# The verifier's reads are held

`Core.tag π B u p` runs the classical permutation program `p` through three read ports per call
(`taggedPerm`). With memory-keeping marks (`u x s m o = m`) every call of its realization is a read
keeping the memory, and along every path the log of the reads determines the run:

* `heldStep π V s`, `heldEval π V p`: the permutation calls answered by the **partial** view `V`
  (`none` as soon as a read cell is empty).
* `held_tag`: along every path of `realizeT v (tag π B u p)` reaching the value `a` with the log
  `L`, every database view holding `L` runs `p` to `some a`, and `L` has one read of each of
  `h`, `k`, `k'` per call.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open IPFunctor OracleSpec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Stopped Core

section reads

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop}

/-- **One lifted read is held**, with the read value appended to the log. -/
theorem held_readCall (v : (s : S) → D s) (c : HwRead X Z M) (B : QReg)
    {Q : QueryLog (spongeOSpec X Z) → c.Result → Prop} {L : QueryLog (spongeOSpec X Z)}
    (hk : KeepUpd c) (h : ∀ r w, out c r = some w → Q (L ++ [⟨query c, w⟩]) r) :
    Held (T := recSpec S M) Q (realizeT (good := good) v (readLiftQ good (readCall c B))) L := by
  cases c with
  | readH z upd =>
    exact ⟨fun m o ↦ Prod.ext rfl (hk m.2 o), fun r w hw _ ↦ h (r.1, r.2.2) w hw⟩
  | readK x upd =>
    exact ⟨fun m o ↦ Prod.ext rfl (hk m.2 o), fun r w hw _ ↦ h (r.1, r.2.2) w hw⟩
  | readK' x upd =>
    exact ⟨fun m o ↦ Prod.ext rfl (hk m.2 o), fun r w hw _ ↦ h (r.1, r.2.2) w hw⟩

/-- A held value is a held program's continuation. -/
theorem held_realize_pure (v : (s : S) → D s) {α : Type} {B : QReg}
    {Q : QueryLog (spongeOSpec X Z) → α → Prop} {L : QueryLog (spongeOSpec X Z)} (a : α)
    (h : Q L a) :
    Held (T := recSpec S M) Q (realizeT (good := good) v
      (readLiftQ good (QuantumComp₂.pure a : QComp (hwReadSpec X Z M) B B α))) L :=
  h

/-- **One permutation call by three held reads.** -/
theorem held_taggedPerm (v : (s : S) → D s) (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z)
    (u : X × Z → M → Option X → M) (hu : ∀ t m o, u t m o = m)
    {Q : QueryLog (spongeOSpec X Z) → X × Z → Prop} {L : QueryLog (spongeOSpec X Z)}
    (h : ∀ (a : Z) (b : Z) (w : X),
      Q (L ++ [⟨.k s.1, a⟩] ++ [⟨.k' (π (s.1, s.2 + a)).1, b⟩] ++
        [⟨.h ((π (s.1, s.2 + a)).2 + b), w⟩])
        ((π (s.1, s.2 + a)).1 + w, (π (s.1, s.2 + a)).2 + b)) :
    Held (T := recSpec S M) Q
      (realizeT (good := good) v (readLiftQ good (taggedPerm π B s u))) L := by
  unfold taggedPerm
  rw [readLift_bind₂, realizeT_bind₂]
  refine Held.bind (held_readCall v _ B (fun _ _ ↦ rfl) fun r a ha ↦ ?_)
  obtain ⟨r1, rm⟩ := r
  obtain rfl : r1 = some a := ha
  rw [readLift_bind₂, realizeT_bind₂]
  refine Held.bind (held_readCall v _ B (fun _ _ ↦ rfl) fun r' b hb ↦ ?_)
  obtain ⟨r1', rm'⟩ := r'
  obtain rfl : r1' = some b := hb
  rw [QuantumComp₂.map_eq_bind_pure, readLift_bind₂, realizeT_bind₂]
  refine Held.bind (held_readCall v _ B (fun m o ↦ hu _ m o) fun r'' w hw ↦ ?_)
  obtain ⟨r1'', rm''⟩ := r''
  obtain rfl : r1'' = some w := hw
  refine held_realize_pure v _ ?_
  exact h a b w

end reads

section tag

open QuantumBridge

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] {good : LazyProg X Z S D → Prop} {α : Type}

/-- One permutation call answered by a partial view of the databases. -/
def heldStep (π : Equiv.Perm (X × Z)) (V : DbReg X Z) (s : X × Z) : Option (X × Z) :=
  (V.2.1 s.1).bind fun a ↦
    (V.2.2 (π (s.1, s.2 + a)).1).bind fun b ↦
      (V.1 ((π (s.1, s.2 + a)).2 + b)).map fun w ↦
        ((π (s.1, s.2 + a)).1 + w, (π (s.1, s.2 + a)).2 + b)

/-- **A permutation program answered by a partial view of the databases**: `none` as soon as a
read cell is empty. -/
def heldEval (π : Equiv.Perm (X × Z)) (V : DbReg X Z) : PermProg α → Option α
  | .pure a => some a
  | .call x k => (heldStep π V (keccakStateEquiv x)).bind fun s ↦
      heldEval π V (k (keccakStateEquiv.symm s))

theorem readCount_append_single (port : SpongePort) (L : QueryLog (spongeOSpec X Z))
    (e : (q : SpongeQuery X Z) × spongeOSpec X Z q) :
    readCount port (L ++ [e]) = readCount port L + if e.1.port = port then 1 else 0 := by
  simp [readCount, List.countP_append]

/-- **Every path of the tagged program is held**: the view of every register holding the log of
the path runs the program to the value of the path, with one read of each function per call. -/
theorem held_tag (v : (s : S) → D s) (π : Equiv.Perm (X × Z)) (B : QReg)
    (u : Model.KeccakState → X × Z → M → Option X → M) (hu : ∀ x t m o, u x t m o = m)
    (p₀ : PermProg α) :
    ∀ (p : PermProg α) (n : ℕ) (L : QueryLog (spongeOSpec X Z)), Within p n →
      (∀ V : DbReg X Z, DbReg.Agrees L V → heldEval π V p₀ = heldEval π V p) →
      Held (T := recSpec S M) (fun L' a ↦ readCount .h L' ≤ readCount .h L + n ∧
          readCount .k L' ≤ readCount .k L + n ∧ readCount .k' L' ≤ readCount .k' L + n ∧
          ∀ V : DbReg X Z, DbReg.Agrees L' V → heldEval π V p₀ = some a)
        (realizeT (good := good) v (tag π B u p)) L
  | .pure a, n, L, _, hext =>
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, fun V hV ↦ hext V hV⟩
  | .call x k, 0, _, hn, _ => hn.elim
  | .call x k, n + 1, L, hn, hext => by
    unfold tag
    rw [compile, readLift_bind₂, realizeT_bind₂]
    refine Held.bind ?_
    rw [QuantumComp₂.map_eq_bind_pure, readLift_bind₂, realizeT_bind₂]
    refine Held.bind (held_taggedPerm v π B _ (u x) (hu x) fun a b w ↦ ?_)
    refine held_realize_pure v _ ?_
    set s := keccakStateEquiv x with hs
    set L' := L ++ [⟨.k s.1, a⟩] ++ [⟨.k' (π (s.1, s.2 + a)).1, b⟩] ++
      [⟨.h ((π (s.1, s.2 + a)).2 + b), w⟩] with hL'
    have hc : ∀ port : SpongePort, readCount port L' = readCount port L + 1 := by
      intro port
      rw [hL', readCount_append_single, readCount_append_single, readCount_append_single]
      cases port <;> simp [SpongeQuery.port]
    have ih := held_tag v π B u hu p₀ (k (keccakStateEquiv.symm
      ((π (s.1, s.2 + a)).1 + w, (π (s.1, s.2 + a)).2 + b))) n L' (hn _) fun V hV ↦ by
        have hL : DbReg.Agrees L V := fun e he ↦ hV e (by simp [hL', he])
        have h1 : V.2.1 s.1 = some a := hV ⟨.k s.1, a⟩ (by simp [hL'])
        have h2 : V.2.2 (π (s.1, s.2 + a)).1 = some b :=
          hV ⟨.k' (π (s.1, s.2 + a)).1, b⟩ (by simp [hL'])
        have h3 : V.1 ((π (s.1, s.2 + a)).2 + b) = some w :=
          hV ⟨.h ((π (s.1, s.2 + a)).2 + b), w⟩ (by simp [hL'])
        rw [hext V hL, heldEval, ← hs, heldStep, h1, Option.bind_some, h2, Option.bind_some, h3,
          Option.map_some, Option.bind_some]
    refine ih.mono fun L'' a' ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, h4⟩
    · rw [hc] at h1; omega
    · rw [hc] at h2; omega
    · rw [hc] at h3; omega

end tag

end leanSphincs.QuantumGame.Qrpm.Judge
