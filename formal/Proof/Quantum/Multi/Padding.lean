module

public import Proof.Qrpm.Multi.Instances
import Proof.Quantum.Games.Restriction
import Proof.Quantum.Multi.OneLaw

/-! # Adding unused public keys

An injection on users relabels the signing ports, the transcript and the forgery. Quantum
operations, permutation ports and both charges stay unchanged. The unused seed coordinates
can then be integrated out independently of the common permutation.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open IPFunctor _root_.Quantum _root_.Quantum.QuantumComp
open scoped ENNReal

variable {n N P : ℕ} {J : Type} {T : J → QReg}

namespace Padding

variable (ι : Fin n ↪ Fin N) {X Y : QReg → Type}

private def liftAux : {A : QReg} → IFreeM (toIPFunctor LocalSig.instruments (taggedSpec n T)) X A →
    IFreeM (toIPFunctor LocalSig.instruments (taggedSpec N T)) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k => .liftBind (Cmd.prim o) fun b ↦ liftAux (k b)
  | _, .liftBind (Cmd.query (.direct b) E e) k =>
    .liftBind (Cmd.query (TaggedPort.direct b) E e) fun r ↦ liftAux (k r)
  | _, .liftBind (Cmd.query (.sign u m) E e) k =>
    .liftBind (Cmd.query (TaggedPort.sign (ι u) m) E e) fun r ↦ liftAux (k r)

private def liftProgram {A : QReg} (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) :
    QuantumComp LocalSig.instruments (taggedSpec N T) X A := liftAux ι x

private theorem run (O : QuantumRuntime (directSpec T)) (sign : Fin N → Req → Resp)
    {A : QReg} (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) :
    (runtimeOf O sign).run .instruments (liftProgram ι x) =
      (runtimeOf O (sign ∘ ι)).run .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (QuantumRuntime.run_pure (runtimeOf O sign) .instruments y).trans
      (QuantumRuntime.run_pure (runtimeOf O (sign ∘ ι)) .instruments y).symm
  | primBind _ o k ih =>
    change (runtimeOf O sign).run .instruments (QuantumComp.primBind o fun b ↦ liftProgram ι (k b)) = _
    rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E e k ih =>
    cases i with
    | direct b =>
      change (runtimeOf O sign).run .instruments (QuantumComp.queryBind (spec := taggedSpec N T)
        (.direct b) E e fun r ↦ liftProgram ι (k r)) = _
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | sign u m =>
      change (runtimeOf O sign).run .instruments (QuantumComp.queryBind (spec := taggedSpec N T)
        (.sign (ι u) m) E e fun r ↦ liftProgram ι (k r)) = _
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)

private theorem run₂ (O : QuantumRuntime (directSpec T)) (sign : Fin N → Req → Resp)
    {A B : QReg} {α : Type} (x : QComp (taggedSpec n T) A B α) :
    (runtimeOf O sign).run₂ .instruments (liftProgram ι x) =
      (runtimeOf O (sign ∘ ι)).run₂ .instruments x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective) (run ι O sign x)

private def relabel (l : Log n) : Log N := l.map (Prod.map ι id)

private theorem log_lift (leaf : ∀ A, X A → Log N → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (l : Log n) :
    logSigns leaf (liftProgram ι x) (relabel ι l) =
      liftProgram ι (logSigns (fun A y t ↦ leaf A y (relabel ι t)) x l) := by
  induction x using QuantumComp.inductionOn generalizing l with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down l)
  | queryBind _ i E e k ih =>
    cases i with
    | direct b => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down l)
    | sign u m =>
      refine congrArg (IFreeM.liftBind _) (funext fun r ↦ ?_)
      have h := ih r.down (l ++ [(u, m, r.down)])
      unfold relabel at h
      rw [List.map_append] at h
      exact h

private theorem count_lift (leaf : ∀ A, X A → ℕ × ℕ → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (k : ℕ × ℕ) :
    QuantumGame.countFrom (charge (T := T) direct) (charge signing) leaf (liftProgram ι x) k =
      liftProgram ι (QuantumGame.countFrom (charge direct) (charge signing) leaf x k) := by
  induction x using QuantumComp.inductionOn generalizing k with
  | pure _ y => rfl
  | primBind _ o f ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E e f ih =>
    cases i <;> exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

open OneUser

private def pad (a : TaggedAdversary n T) : TaggedAdversary N T :=
  fun pk ↦ liftProgram ι (QuantumComp₂.map (Prod.map ι id) (a (pk ∘ ι)))

private def output (y : Output n) : Output N := (Prod.map ι id y.1, relabel ι y.2)

private theorem logged_pad (a : TaggedAdversary n T) (pk : Fin N → PK) :
    logged (pad ι a pk) = liftProgram ι (QuantumComp₂.map (output ι) (logged (a (pk ∘ ι)))) := by
  refine (log_lift ι _ (QuantumComp₂.map (Prod.map ι id) (a (pk ∘ ι))) []).trans ?_
  exact congrArg (liftProgram ι) ((logSigns_imap _ _ _ _).trans
    (imap_logSigns (Y := QuantumComp₂.Leaf U (Output n)) (Z := QuantumComp₂.Leaf U (Output N))
      (fun _ (l : QuantumComp₂.Leaf U (Forgery n) _) log ↦ ⟨l.1, (l.2, log)⟩)
      (fun _ (y : QuantumComp₂.Leaf U (Output n) _) ↦ ⟨y.1, output ι y.2⟩) (a (pk ∘ ι)) []).symm)

private def result (y : GameResult n) : GameResult N := (output ι y.1, y.2)

private theorem counted_pad (a : TaggedAdversary n T) (pk : Fin N → PK) :
    counted (logged (pad ι a pk)) =
      liftProgram ι (QuantumComp₂.map (result ι) (counted (logged (a (pk ∘ ι))))) := by
  rw [logged_pad]
  exact (count_lift ι _ _ _).trans (congrArg (liftProgram ι)
    ((countFrom_imap_leaf _ _ _ _ _ _).trans (imap_countFrom (charge direct) (charge signing)
      QuantumGame.countLeaf (fun _ (y : QuantumComp₂.Leaf U (GameResult n) _) ↦
        (⟨y.1, result ι y.2⟩ : QuantumComp₂.Leaf U (GameResult N) _))
      (logged (a (pk ∘ ι))) (0, 0)).symm))

private theorem law (O : QuantumRuntime (directSpec T)) (h : Honest N) (a : TaggedAdversary n T) :
    countLawOf O h (pad ι a) = @MeasureTheory.Measure.map _ _ ⊤ ⊤ (result ι)
      (countLawOf O (h ∘ ι) a) := by
  let _ : MeasurableSpace (GameResult N) := ⊤
  let _ : MeasurableSpace (GameResult n) := ⊤
  have hr : (runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
      (counted (logged (pad ι a fun u ↦ (h u).pk))) =
        ((runtimeOf O fun u ↦ (h (ι u)).sign).run₂ .instruments
          (counted (logged (a fun u ↦ (h (ι u)).pk)))).map (result ι) := by
    rw [counted_pad, run₂, QuantumRuntime.run₂_map]
    rfl
  exact (congrArg (fun d ↦ DSubInstrument.outcomeMeasure d ((SubState.basis ()).prod O.init))
    hr).trans (SubInstrument.outcomeMeasure_map_eq_map measurable_from_top _ _)

private theorem wins_result (h : Honest N) (q B s : ℕ) (y : GameResult n) :
    winsWithin h q B s (result ι y) ↔ winsWithin (h ∘ ι) q B s y := by
  have hu : userCount (ι y.1.1.1) (result ι y) = userCount y.1.1.1 y := by
    simp [userCount, result, output, relabel, ← List.countP_eq_length_filter, List.countP_map,
      Function.comp_def]
  have hm (x : Fin n × Req × Resp) : Prod.map ι id x ∈ relabel ι y.1.2 ↔ x ∈ y.1.2 :=
    List.mem_map_of_injective (by intro a b he; simpa [Prod.ext_iff] using he)
  change ( _ ∧ Prod.map ι id (y.1.1.1, y.1.1.2.1, some y.1.1.2.2) ∉ relabel ι y.1.2) ∧
    y.2.1 ≤ q ∧ y.2.2 ≤ B ∧ userCount (ι y.1.1.1) (result ι y) ≤ s ↔ _
  rw [hm, hu]
  rfl

private theorem within (O : QuantumRuntime (directSpec T)) (h : Honest N) (q B s : ℕ)
    (a : TaggedAdversary n T) : winWithin O h q B s (pad ι a) = winWithin O (h ∘ ι) q B s a := by
  let _ : MeasurableSpace (GameResult N) := ⊤
  let _ : MeasurableSpace (GameResult n) := ⊤
  rw [winWithin, law, MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  exact congrArg _ (Set.ext (wins_result ι h q B s))

end Padding

theorem rpmChoiceWinWithin_pad (p : Spec.Profile) (q B s : ℕ) (h : n ≤ N)
    (a : Adversary n P Parallel.CoherentPermutationPorts) :
    ∃ b : Adversary N P Parallel.CoherentPermutationPorts,
      rpmChoiceWinWithin p q B s a = rpmChoiceWinWithin p q B s b := by
  let ι : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  refine ⟨Padding.pad ι a, ?_⟩
  rw [rpmChoiceWinWithin, rpmChoiceWinWithin, sampledWinWithin_uniform, sampledWinWithin_uniform,
    avg_prod, avg_prod]
  refine avg_congr fun σ ↦ ?_
  refine (avg_restrict ι (fun z : Fin n → Seed ↦ winWithin (choicePermutations P (σ, z))
    (permHonest p (σ, z)) q B s a)).symm.trans ?_
  exact avg_congr fun z ↦ (Padding.within ι (choicePermutations P (σ, z))
    (permHonest p (σ, z)) q B s a).symm

end leanSphincs.QuantumGame.Multi
