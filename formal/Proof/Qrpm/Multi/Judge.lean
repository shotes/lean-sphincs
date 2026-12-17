module

public import Proof.Qrpm.Multi.Template
public import Proof.Qrpm.Assembly.JudgeWindow
public import Proof.Qrom.Multi.Outcome
public import Proof.Qrom.Assembly.JudgeLeaf

@[expose] public section

/-!
# The selected user's QRPM verifier on the joint machine

`judgeₙ π p A w o` runs, once on the output branch, the tagged verifier of the **selected** user
`o.1.1` on its forgery `o.1.2` against that user's key `A i ‖ rootBytes p (ys w i)`, with the
user's table `table w i`, through the three read ports of the one shared hardwired register of the
joint machine `Machineₙ`. The marks keep the memory. The tagged log only decides freshness
(`Multi.Shared.Won`, through `localLog`).

* `judgeₙ_calls`, `judgeₙ_nonKeep`: at most `3 · 920` calls on every path, all reads keeping the
  memory;
* `judgeₙ_heldD`: along every path, every database view holding the path's log runs the selected
  user's verifier (`heldEval`) to the path's verdict; hence the judge is held for the decompressed
  leaf predicate `LeafGoodD` of every event containing the registers whose view holds an accepting
  log of a fresh forgery of the selected user.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor OracleSpec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid leanSphincs.QuantumBridge Stopped
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Core leanSphincs.QuantumGame.Qrpm.Judge
  leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged leanSphincs.QuantumGame.StaticWave.GraphSigner
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning (keepMark judgeKey)
open leanSphincs.QuantumGame.Qrom.Assembly.JudgeLeaf (LeafGoodD)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Spec.Profile)
  {n : ℕ} (A : Fin n → Private.Word) (w : @World p.params n)

/-- The scalar output of the selected user: its forgery and its projected log. -/
def localOut (o : Multi.Output n) : QuantumGame.Output := (o.1.2, localLog o.1.1 o.2)

/-- **The selected user's verifier on the joint machine.** -/
noncomputable def judgeₙ (o : Multi.Output n) :
    QComp (@Machineₙ p.params M n) U U (Multi.Output n × Bool) :=
  letI := p.params
  let z : QComp (Kitₙ M n) U U (Multi.Output n × Bool) :=
    QuantumComp₂.map (fun r ↦ (o, r))
      (tag π U (keepMark : leanSphincs.QuantumGame.Qrpm.GraphKey.Mark (Fin n → M))
        (verifyProg (A o.1.1) (table w o.1.1) (judgeKey p (A o.1.1) (ys w o.1.1)) o.1.2))
  realizeT w z

/-- **The judge makes at most `3 · 920` calls** on every path. -/
theorem judgeₙ_calls (o : Multi.Output n) :
    IFreeM.IsChargeBound (judgeₙ (M := M) π p A w o) (portCharge fun _ ↦ 1) (3 * 920) := by
  let := p.params
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (tag_verify_charge w _ (r := 1) (fun _ ↦ le_rfl) π
    (fun _ ↦ (keepMark : leanSphincs.QuantumGame.Qrpm.GraphKey.Mark (Fin n → M))) (A o.1.1)
    (table w o.1.1) _
    o.1.2) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- **The judge makes only reads that keep the memory.** -/
theorem judgeₙ_nonKeep (o : Multi.Output n) :
    IFreeM.IsChargeBound (judgeₙ (M := M) π p A w o)
      (portCharge (nonKeep X Z (Finset (@Coord p.params n) × (Fin n → M))
        (recSpec (@Coord p.params n) (Fin n → M)))) 0 := by
  let := p.params
  have hκ : ∀ c : HwRead X Z (Fin n → M), KeepUpd c →
      readCharge (nonKeep X Z (Finset (Coord n) × (Fin n → M))
        (recSpec (Coord n) (Fin n → M))) (.inr c) = 0 := by
    intro c hc
    have hl : KeepUpd (liftRead (S := Coord n) c) := by
      cases c <;> exact fun m o ↦ Prod.ext rfl (hc m.2 o)
    simp only [readCharge, nonKeep, hl, ↓reduceIte]
  have htp : ∀ (s : X × Z) (u : X × Z → (Fin n → M) → Option X → Fin n → M),
      (∀ t m o, u t m o = m) →
      IFreeM.IsChargeBound (taggedPerm π U s u) (portCharge (readCharge (nonKeep X Z
        (Finset (Coord n) × (Fin n → M)) (recSpec (Coord n) (Fin n → M))))) 0 := by
    intro s u hu
    unfold taggedPerm
    refine (FreeM₂.isChargeBound_bind ((isChargeBound_readCall _ (.readK s.1 keepR) U).mono
      (hκ (.readK s.1 keepR) fun _ _ ↦ rfl).le) fun r₁ ↦ FreeM₂.isChargeBound_bind
        ((isChargeBound_readCall _ (.readK' (π (s.1, s.2 + r₁.1.getD 0)).1 keepR) U).mono
          (hκ (.readK' (π (s.1, s.2 + r₁.1.getD 0)).1 keepR) fun _ _ ↦ rfl).le) fun r₂ ↦
          GraphCost.isChargeBound_map _ ((isChargeBound_readCall _
            (.readH ((π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)
              (u ((π (s.1, s.2 + r₁.1.getD 0)).1, (π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)))
              U).mono (hκ (.readH ((π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)
              (u ((π (s.1, s.2 + r₁.1.getD 0)).1, (π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)))
                fun m o ↦ hu _ m o).le)).mono (by omega)
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _
    (fun x ↦ GraphCost.isChargeBound_map _ (htp _ _ fun _ _ _ ↦ rfl)) _ 920
      (GraphCost.within_verifyProg _ _ _ o.1.2))) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono
    (by omega)

/-- **The judge is held** for the decompressed leaf predicate of every event `B` containing the
registers of `Inv` whose view holds an accepting log of the selected user's verifier on a fresh
forgery, the log also held by a decompressed register of `I` without empty cell. -/
theorem judgeₙ_heldD (o : Multi.Output n) (B : Set (@Storeₙ p.params M n))
    (Inv : Hw X Z × (Finset (@Coord p.params n) × (Fin n → M)) → Prop)
    (I : @Storeₙ p.params M n → Prop)
    (hIncl : ∀ L : QueryLog (spongeOSpec X Z),
      (∃ s₀ : @Storeₙ p.params M n, I s₀ ∧ NoBotDb s₀.1 ∧ DbReg.Agrees L (hwView s₀.2.1 s₀.1)) →
      (∀ V : DbReg X Z, DbReg.Agrees L V →
        heldEval π V (verifyProg (A o.1.1) (@table p.params n w o.1.1)
          (judgeKey p (A o.1.1) (@ys p.params n w o.1.1)) o.1.2) = some true) →
      fresh (localOut o) → ∀ s : @Storeₙ p.params M n, Inv s.2 →
        DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B) :
    Held (T := recSpec (@Coord p.params n) (Fin n → M))
      (LeafGoodD B Inv I Shared.Won 920 920 920) (judgeₙ (M := M) π p A w o) [] := by
  let := p.params
  unfold judgeₙ
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_tag w π U (keepMark : leanSphincs.QuantumGame.Qrpm.GraphKey.Mark (Fin n → M))
    (fun _ _ _ _ ↦ rfl) (verifyProg (A o.1.1) (table w o.1.1) (judgeKey p (A o.1.1) (ys w o.1.1))
      o.1.2) _ 920 [] (GraphCost.within_verifyProg _ _ _ o.1.2) fun _ _ ↦ rfl).mono
    fun L r ⟨h1, h2, h3, h4⟩ ↦ ?_)
  intro hw
  obtain ⟨hr, hfr⟩ := (Shared.mem_Won o r).1 hw
  simp only [readCount, List.countP_nil, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3, fun hex s hs hag ↦
    hIncl L hex (fun V hV ↦ (h4 V hV).trans (congrArg some hr)) hfr s hs hag⟩

end leanSphincs.QuantumGame.Multi.Qrpm

end
