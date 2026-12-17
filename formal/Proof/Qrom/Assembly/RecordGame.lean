module

public import Proof.Qrom.Assembly.CoreTable
public import Proof.Qrom.Assembly.Publish
public import Proof.Quantum.Stopped.TranslateCost

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Stopped QuantumBridge Private Spec _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open Qrpm.Core (Prog compile)
open scoped ENNReal
open IPFunctor

abbrev hPort : Unit → SpongePort := fun _ ↦ .h

theorem erased_eq (sg : Answer (Rd Unit)) {A B : QReg} {α : Type} (x : QComp (spec OnlyH) A B α) :
    erased hPort sg x = readSigns sg x := by
  induction x using QuantumComp₂.inductionOn with
  | pure => rfl
  | primBind A B o k ih =>
    change QuantumComp₂.primBind o (fun r ↦ erased hPort sg (k r)) =
      QuantumComp₂.primBind o (fun r ↦ readSigns sg (k r))
    rw [funext ih]
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      change (QuantumComp₂.queryBind (.inl .h) E e (fun r ↦ erased hPort sg (k r)) :
        QComp (Rd Unit) A _ _) =
        (QuantumComp₂.queryBind (.inl .h) E e (fun r ↦ readSigns sg (k r)) :
          QComp (Rd Unit) A _ _)
      congr 1
      exact funext ih
    | sign m =>
      change QuantumComp₂.bind (signCallQ sg m E e) (fun r ↦ erased hPort sg (k r)) =
        QuantumComp₂.bind (signCallQ sg m E e) (fun r ↦ readSigns sg (k r))
      rw [funext ih]

variable {S : Type} {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg DigestResponse Address S D → Prop} {α : Type}

abbrev Update (M : Type) := Bytes → M → Option DigestResponse → M

noncomputable def tagH (B : QReg) (u : Update M) (x : Bytes) : QComp (Rd M) B B DigestResponse :=
  (readCall (.readH (address x) (u x)) B).map fun r ↦ r.1.getD 0

theorem compileH_erases (v : (s : S) → D s) (B : QReg) (u : Update M) (p : Prog Bytes DigestResponse α) :
    ReadsRel good v (compile (tagH B u) p) (compile (hcall B) p) := by
  induction p with
  | pure a => exact readsRel_pure v a
  | call x k ih =>
    have h : ReadsRel good v (tagH B u x) (hcall B x) := by
      unfold tagH hcall
      rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.map_eq_bind_pure]
      exact readsRel_readH_bind v _ _ _ fun _ _ ↦ readsRel_pure v _
    exact h.bind ih

abbrev Tmpl (S : Type) (D : S → Type) (M : Type) :=
  tmplSpec DigestResponse Address S D M (fun _ ↦ True)

/-- The actual scheme run with a memory that can depend on the request, the bytes queried,
and the oracle answer. Only the signer's reads update it. -/
noncomputable def recorded (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases)
    (u : Req → Update M) : QComp (Tmpl S D M) U U (Output × Bool) :=
  QuantumComp₂.bind (readLiftQ _ (compile (hcall (M := M) U)
    (Spec.Gen.keygen (progHashes P T R) zeros.toList p.b))) fun k ↦
      QuantumComp₂.bind (template hPort (fun m B ↦ readLiftQ _
        (compile (tagH B (u m)) (Spec.Gen.sign (progHashes P T R) k.2 m.toList)))
        (logged (b k.1))) fun o ↦
          QuantumComp₂.map (fun r ↦ (o, r)) (readLiftQ _ (compile (hcall (M := M) U)
            (Spec.Gen.verify (progHashes P T R) k.1 o.1.1.toList o.1.2)))

theorem recorded_erases (L : Hw DigestResponse Address) (v : (s : S) → D s)
    (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) (u : Req → Update M) :
    Erases L v (recorded p b P T R u) (gameQ p b P T R) := by
  let keep : Update M := fun x ↦ keepUpd (address x)
  unfold recorded gameQ
  refine Erases.bind (Erases.read (compileH_erases v U keep _)) fun k ↦ ?_
  have h := erases_template hPort (L := L) (good := fun _ ↦ True)
    (fun m B ↦ Erases.read (compileH_erases v B (u m)
      (Spec.Gen.sign (progHashes P T R) k.2 m.toList))) (logged (b k.1))
  rw [erased_eq] at h
  exact h.bind fun o ↦ (Erases.read (compileH_erases v U keep _)).map _

/-- The private game as an average of realized programs on the graded record runtime.
The equality is independent of the memory transition, with no postselection on success. -/
theorem privateWin_recorded (p : Profile) (b : Adversary OnlyH) (m₀ : M) (u : Req → Update M) :
    privateWin p b =
    letI : MeasurableSpace (Output × Bool) := ⊤
    letI := p.params
    avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v : Graph.Act → DigestResponse ↦
      (runtime1R DigestResponse Address ((Graph.Tg p P T).toLazy.hwOf v) (∅, m₀)).evalDist₂
        .instruments (realizeT (D := fun _ ↦ DigestResponse) v (recorded p b P T R u))
          (SubState.basis ()) Won := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let _ := p.params
  rw [privateWin_eq_runtime1_graph ()]
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ avg_congr fun v ↦ ?_
  exact congrArg (· Won) ((recorded_erases (D := fun _ ↦ DigestResponse)
    ((Graph.Tg p P T).toLazy.hwOf v) v p b P T R u).law (∅, m₀) (SubState.basis ())).symm

theorem recorded_disc [DecidableEq S] (p : Profile) (b : Adversary OnlyH)
    (P : Word) (T : Table) (R : Bases) (u : Req → Update M) :
    Disc (recorded (D := D) p b P T R u) ∅ := by
  unfold recorded
  refine disc₂_bind _ _ (disc_readLift _ _) fun _ L _ ↦ ?_
  refine disc₂_bind _ _ (disc_mono _ (Finset.empty_subset L) (disc_template hPort
    (fun _ _ ↦ disc_readLift _ _) _)) fun _ L' _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact disc₂_bind _ _ (disc_readLift _ L') fun _ _ _ ↦ trivial

theorem recorded_keeps (p : Profile) (b : Adversary OnlyH)
    (P : Word) (T : Table) (R : Bases) (u : Req → Update M) :
    KeepsLab (recorded (D := D) p b P T R u) := by
  unfold recorded
  refine keepsLab₂_bind _ _ (keepsLab_readLift _) fun _ ↦ ?_
  refine keepsLab₂_bind _ _ (keeps_template hPort (fun _ _ ↦ keepsLab_readLift _) _) fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact keepsLab₂_bind _ _ (keepsLab_readLift _) fun _ ↦ trivial

end leanSphincs.QuantumGame.Qrom.Assembly
