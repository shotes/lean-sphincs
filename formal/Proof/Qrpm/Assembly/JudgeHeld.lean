module

public import Proof.Qrpm.Assembly.JudgeTag
public import Proof.Qrpm.Assembly.ShadowEvent
public import Proof.Qrpm.Assembly.CoreMain

@[expose] public section

/-!
# The held verifier in the shadow world

`heldEval π V p` runs a permutation program on a partial view `V` of the sponge functions. Here:

* `heldEval_mono`: a run on `V` is the same run on every view `V'` holding the cells of `V`
  (`Shadow.Sub V V'`).
* `sub_hwView`: for a physical register `W ⊆ F` with live databases free on the hidden rows
  (`Shadow.NoContact F W D`), the physical view `hwView W D` is a subview of the shadow view
  `hwView F D`.
* `heldEval_eval`: a run on a view is the run of the program on the actual permutation
  `toKeccak (spongePerm t π)` for every total `t` agreeing with the view (`Fills`).
* `shadowKeys`: the total functions of the shadow world, the frozen register `F` over the live
  databases, which agree with `hwView F D` (`fills_shadowKeys`).
* `heldEval_shadow`: **a physical held run is the actual run in the shadow world**, and
  `verifyProg_shadow`: a held verifier acceptance is a byte verifier acceptance of
  `Private`'s hashes over the shadow world's Keccak permutation.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Shadow Spec Private Stopped

/-! ## Monotonicity in the view -/

theorem heldStep_mono {π : Equiv.Perm (X × Z)} {V V' : DbReg X Z} (hV : Sub V V')
    {s r : X × Z} (h : heldStep π V s = some r) : heldStep π V' s = some r := by
  unfold heldStep at h ⊢
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hV.2.1 _ _ ha, Option.bind_some, hV.2.2 _ _ hb, Option.bind_some, hV.1 _ _ hw,
    Option.map_some]

/-- **A held run is held by every larger view.** -/
theorem heldEval_mono {α : Type} {π : Equiv.Perm (X × Z)} {V V' : DbReg X Z} (hV : Sub V V') :
    ∀ (p : PermProg α) {a : α}, heldEval π V p = some a → heldEval π V' p = some a
  | .pure _, _, h => h
  | .call x k, a, h => by
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    show (heldStep π V' (keccakStateEquiv x)).bind _ = some a
    rw [heldStep_mono hV hs, Option.bind_some]
    exact heldEval_mono hV _ h

/-- **The physical view is a subview of the shadow view.** -/
theorem sub_hwView {F W D : DbReg X Z} (hs : Sub W F) (hc : NoContact F W D) :
    Sub (hwView W D) (hwView F D) :=
  ⟨fun z _ h ↦ or_of_sub (hs.1 z) (hc.1 z) h, fun x _ h ↦ or_of_sub (hs.2.1 x) (hc.2.1 x) h,
    fun x _ h ↦ or_of_sub (hs.2.2 x) (hc.2.2 x) h⟩

/-! ## Total functions -/

/-- The total functions `t` agree with every cell of the view `V`. -/
def Fills (V : DbReg X Z) (t : SpongeKeys X Z) : Prop :=
  (∀ z a, V.1 z = some a → t.1 z = a) ∧ (∀ x a, V.2.1 x = some a → t.2.1 x = a) ∧
    ∀ x a, V.2.2 x = some a → t.2.2 x = a

theorem heldStep_spongePerm {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) {s r : X × Z} (h : heldStep π V s = some r) : spongePerm t π s = r := by
  unfold heldStep at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [← ht.2.1 _ _ ha] at hb hw ⊢
  rw [← ht.2.2 _ _ hb] at hw ⊢
  rw [← ht.1 _ _ hw]
  rfl

/-- **A held run is the actual run** at every total `t` agreeing with the view. -/
theorem heldEval_eval {α : Type} {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) :
    ∀ (p : PermProg α) {a : α}, heldEval π V p = some a →
      p.eval (toKeccak (spongePerm t π)) = a
  | .pure _, _, h => Option.some_inj.1 h
  | .call x k, a, h => by
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have e : toKeccak (spongePerm t π) x = keccakStateEquiv.symm s := by
      rw [← heldStep_spongePerm ht hs]
      rfl
    show Prog.eval _ (k (toKeccak (spongePerm t π) x)) = a
    rw [e]
    exact heldEval_eval ht _ h

/-! ## The shadow world -/

/-- The total functions of the shadow world: the frozen register `F` over the live databases `D`
(`0` elsewhere). -/
def shadowKeys (F D : DbReg X Z) : SpongeKeys X Z :=
  overwrite F (DbReg.toDbs D).fill

theorem fills_shadowKeys (F D : DbReg X Z) : Fills (hwView F D) (shadowKeys F D) := by
  refine ⟨fun z a h ↦ ?_, fun x a h ↦ ?_, fun x a h ↦ ?_⟩
  · change (F.1 z).getD ((D.1 z).getD 0) = a
    change (F.1 z).or (D.1 z) = some a at h
    cases hF : F.1 z <;> rw [hF] at h <;> simp_all
  · change (F.2.1 x).getD ((D.2.1 x).getD 0) = a
    change (F.2.1 x).or (D.2.1 x) = some a at h
    cases hF : F.2.1 x <;> rw [hF] at h <;> simp_all
  · change (F.2.2 x).getD ((D.2.2 x).getD 0) = a
    change (F.2.2 x).or (D.2.2 x) = some a at h
    cases hF : F.2.2 x <;> rw [hF] at h <;> simp_all

/-- **A physical held run is the actual run in the shadow world.** -/
theorem heldEval_shadow {α : Type} {π : Equiv.Perm (X × Z)} {F W D : DbReg X Z} (hs : Sub W F)
    (hc : NoContact F W D) {p : PermProg α} {a : α} (h : heldEval π (hwView W D) p = some a) :
    p.eval (toKeccak (spongePerm (shadowKeys F D) π)) = a :=
  heldEval_eval (fills_shadowKeys F D) p (heldEval_mono (sub_hwView hs hc) p h)

/-- **A held verifier acceptance is a byte verifier acceptance in the shadow world**, under the
hashes of `Private` over the shadow world's Keccak permutation. -/
theorem verifyProg_shadow {π : Equiv.Perm (X × Z)} {F W D : DbReg X Z} (hs : Sub W F)
    (hc : NoContact F W D) (P : Word) (T : Table) (pk : Bytes) (f : QuantumGame.F)
    (h : heldEval π (hwView W D) (verifyProg P T pk f) = some true) :
    Id.run (Gen.verify (hashes (withBases (publicH (toKeccak (spongePerm (shadowKeys F D) π)))
      zeroBases) P zeros T) pk f.1.toList f.2) = true :=
  (Gen.lifts_verify (hashLifts (toKeccak (spongePerm (shadowKeys F D) π)) zeroBases P T) _ _ _
    ).symm.trans (heldEval_shadow hs hc h)

end leanSphincs.QuantumGame.Qrpm.Judge

end
