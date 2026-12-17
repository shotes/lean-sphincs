module

public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Compile.Basic

@[expose] public section

/-!
# Compiling direct oracle calls in the tagged game

The multi-user game `taggedSpec n T` has the direct ports of `T` and one signing port for each
user and message. A compiler on the direct registers (`QuantumGame.Compiler R R' k` of
`Proof.Quantum.Compile.Basic`, reused unchanged) acts on a tagged program as on a scalar one:
each direct call becomes its framed block, every tagged signing request and every local
instrument is kept.

* `embed` reads a program over `directSpec T` as a program over `taggedSpec n T`; it runs as
  against the direct oracle alone (`run_embed`), makes no signing request
  (`logSigns_embed_bind`, `isChargeBound_embed_of_direct`) and keeps its number of calls
  (`isChargeBound_embed_direct`).
* `compile c a` replaces each direct call of `a` by the block of `c`. Against any target oracle
  `O` and any signer, with any private register, the compiled program runs as the source program
  against `c.oracle O` (`Compile.run_translate`), the log of tagged signing requests commutes
  with compilation (`Compile.logSigns_translate`), hence the fixed-world law of forgery and
  tagged log (`lawOf_compile`) and the winning mass (`winOf_compile`) are those of the source.
* Charges: `k` direct calls per block send a direct budget `q` to `k * q`
  (`isChargeBound_compile_direct`); every charge that ignores direct calls and does not grow on
  signing requests is preserved (`isChargeBound_compile_sign`), in particular the total
  signing count. The selected user and its signing count are preserved at each returning leaf
  (`Compile.targetBound_translate`). Hence `(q, B, s)` goes to `(k * q, B, s)`
  (`taggedBounded_compile`, `bounded_compile`).
* `TaggedBounded`, `taggedWin` and `TaggedSecure` are the path and target budgets, raw sampled winning
  mass and bounded security notion for an arbitrary direct register family; at the parallel
  boundary they are `Bounded` and `sampledWin` (`bounded_iff_taggedBounded`,
  `sampledWin_eq_taggedWin`), and `TaggedSecure` is the counted `Secure` through stopping
  (`secure_iff_taggedSecure`, from `secure_iff_bounded`). Security transfers along a compiler
  whose blocks implement the source oracles (`taggedSecure_of_compile`, `secure_of_compile`).
-/

open IPFunctor
open scoped ENNReal

universe u v w

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.QuantumComp

variable {I J Ω : Type} {n : ℕ}

/-! ## Budgets and security for any direct register family -/

section game

variable {T : J → QReg}

/-- `Bounded`, for an arbitrary family of direct registers. -/
def TaggedBounded (a : TaggedAdversary n T) (q B s : ℕ) : Prop := ∀ pk,
  IFreeM.IsChargeBound (a pk) (charge direct) q ∧
  IFreeM.IsChargeBound (a pk) (charge signing) B ∧
  TargetBound s 0 (a pk)

/-- `sampledWin`, for an arbitrary family of direct registers. -/
noncomputable def taggedWin (μ : Distribution Ω) (O : Ω → QuantumRuntime (directSpec T))
    (h : Ω → Honest n) (a : TaggedAdversary n T) : ℝ≥0∞ :=
  ∑' w, μ.val w * winOf (O w) (h w) a

/-- Bounded security for an arbitrary family of direct registers: depth and total on all paths,
individual cap only for the user selected at a returning leaf. -/
def TaggedSecure (n : ℕ) (T : J → QReg) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec T)) (h : Ω → Honest n) (B s : ℕ)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ q (a : TaggedAdversary n T), TaggedBounded a q B s → taggedWin μ O h a ≤ bound q

variable {P : ℕ} {R : I → QReg}

theorem bounded_iff_taggedBounded {a : Adversary n P R} {q B s : ℕ} :
    Bounded a q B s ↔ TaggedBounded a q B s :=
  Iff.rfl

theorem sampledWin_eq_taggedWin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n)
    (a : Adversary n P R) : sampledWin μ O h a = taggedWin μ O h a :=
  rfl

/-- Counted security is bounded security at the parallel boundary. -/
theorem secure_iff_taggedSecure {μ : Distribution Ω}
    {O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))} {h : Ω → Honest n} {B s : ℕ}
    {bound : ℕ → ℝ≥0∞} :
    Secure n P R μ O h B s bound ↔ TaggedSecure n (Parallel.reg P R) μ O h B s bound :=
  secure_iff_bounded

end game

/-! ## Programs over the direct interface inside the tagged interface -/

section embed

variable {T : J → QReg} {L : LocalSig.{u, v}} {X : QReg → Type w}

/-- The recursion of `embed`. -/
def embedAux : {A : QReg} → IFreeM (toIPFunctor L (directSpec T)) X A →
    IFreeM (toIPFunctor L (taggedSpec n T)) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k => .liftBind (Cmd.prim o) fun b ↦ embedAux (k b)
  | _, .liftBind (Cmd.query i E ℓ) k =>
    .liftBind (Cmd.query (TaggedPort.direct i) E ℓ) fun b ↦ embedAux (k b)

/-- A program over the direct interface, as a program of the tagged game: port `i` becomes the
direct port `i`. -/
def embed {A : QReg} (x : QuantumComp L (directSpec T) X A) : QuantumComp L (taggedSpec n T) X A :=
  embedAux x

theorem embed_pure {A : QReg} (x : X A) :
    embed (n := n) (QuantumComp.pure (L := L) (spec := directSpec T) x) = QuantumComp.pure x :=
  rfl

theorem embed_primBind {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L (directSpec T) X (L.next o b)) :
    embed (n := n) (QuantumComp.primBind o k) =
      QuantumComp.primBind (spec := taggedSpec n T) o fun b ↦ embed (k b) :=
  rfl

theorem embed_queryBind {A : QReg} (i : J) (E : QReg) (ℓ : A ≃ T i × E)
    (k : Unit → QuantumComp L (directSpec T) X (QReg.of (T i × E))) :
    embed (n := n) (QuantumComp.queryBind (spec := directSpec T) i E ℓ k) =
      QuantumComp.queryBind (spec := taggedSpec n T) (TaggedPort.direct i) E ℓ
        fun r ↦ embed (k r) :=
  rfl

/-- An embedded program runs as against the direct oracle: it makes no signing request. -/
theorem run_embed (O : QuantumRuntime (directSpec T)) (sign : Fin n → Req → Resp)
    (Iₗ : L.Interp) {A : QReg} (x : QuantumComp L (directSpec T) X A) :
    (runtimeOf O sign).run Iₗ (embed x) = O.run Iₗ x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    rw [embed_pure]
    exact (QuantumRuntime.run_pure (runtimeOf O sign) Iₗ y).trans
      (QuantumRuntime.run_pure O Iₗ y).symm
  | primBind _ o k ih =>
    rw [embed_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    rw [embed_queryBind, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)

theorem run₂_embed (O : QuantumRuntime (directSpec T)) (sign : Fin n → Req → Resp)
    (Iₗ : L.Interp) {A B : QReg} {α : Type w} (x : QuantumComp₂ L (directSpec T) A B α) :
    (runtimeOf O sign).run₂ Iₗ (embed x) = O.run₂ Iₗ x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (run_embed O sign Iₗ x)

/-- The tagged signing log passes through an embedded program unchanged. -/
theorem logSigns_embed_bind {X Y Z : QReg → Type} (leaf : ∀ u, Y u → Log n → Z u) {A : QReg}
    (y : QuantumComp LocalSig.instruments.{u} (directSpec T) X A)
    (g : ∀ u, X u → QuantumComp LocalSig.instruments.{u} (taggedSpec n T) Y u) (log : Log n) :
    logSigns leaf ((embed y).bind g) log =
      (embed y).bind fun u z ↦ logSigns leaf (g u z) log := by
  induction y using QuantumComp.inductionOn with
  | pure _ x => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)

/-- An embedded program passes all signing counts unchanged to its continuations. -/
theorem targetBound_embed_bind {X : QReg → Type} {A : QReg} {s : ℕ} {used : Fin n → ℕ}
    (y : QuantumComp LocalSig.instruments.{0} (directSpec T) X A)
    (g : ∀ t, X t → QComp (taggedSpec n T) t U (Forgery n))
    (hg : ∀ t z, TargetBound s used (g t z)) :
    TargetBound s used ((embed y).bind g) := by
  induction y using QuantumComp.inductionOn with
  | pure _ x => exact hg _ x
  | primBind _ o k ih => exact fun b ↦ ih b.down
  | queryBind _ i E ℓ k ih => exact fun b ↦ ih b.down

/-- An embedded program with at most `m` calls makes at most `m` direct calls. -/
theorem isChargeBound_embed_direct {A : QReg}
    {x : QuantumComp LocalSig.instruments.{u} (directSpec T) X A} {m : ℕ}
    (h : x.IsTotalQueryBound m) :
    IFreeM.IsChargeBound (embed (n := n) x) (charge direct) m := by
  induction x using QuantumComp.inductionOn generalizing m with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih =>
    rw [isTotalQueryBound_primBind_iff] at h
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h b.down)⟩
  | queryBind _ i E ℓ k ih =>
    rw [isTotalQueryBound_queryBind_iff] at h
    exact ⟨h.1, fun r ↦ ih r.down (h.2 r.down)⟩

/-- An embedded program costs nothing for a charge that ignores direct calls, for example the
total signing count or the signing count of one user. -/
theorem isChargeBound_embed_of_direct (cost : TaggedPort n J → ℕ)
    (hc : ∀ b, cost (.direct b) = 0) {A : QReg}
    (x : QuantumComp LocalSig.instruments.{u} (directSpec T) X A) (m : ℕ) :
    IFreeM.IsChargeBound (embed x) (charge cost) m := by
  induction x using QuantumComp.inductionOn generalizing m with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih => exact ⟨Nat.zero_le _, fun b ↦ ih b.down _⟩
  | queryBind _ i E ℓ k ih => exact ⟨(hc i).le.trans (Nat.zero_le _), fun r ↦ ih r.down _⟩

end embed

/-! ## The compiler lift -/

namespace Compile

variable {R : I → QReg} {R' : J → QReg} {k : ℕ} (c : QuantumGame.Compiler R R' k)

/-- The block of port `i`, on the factor `R i` of the register, as a program of the tagged game. -/
noncomputable def block (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E) :
    QComp (taggedSpec n R') A (QReg.of (R i × E)) Unit :=
  embed (frameBlock (c.blk i) E ℓ)

/-- The program that replaces a direct call. -/
noncomputable def tree (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E) :
    QuantumComp LocalSig.instruments.{0} (taggedSpec n R')
      (fun t ↦ {_b : ULift.{0} Unit // QReg.of (R i × E) = t}) A :=
  QuantumComp.bind (block c i E ℓ) fun _ l ↦ QuantumComp.pure ⟨⟨()⟩, l.1.symm⟩

/-- The program that replaces each command: itself, except for direct calls. -/
noncomputable def substCmd :
    (A : QReg) → (a : Cmd LocalSig.instruments.{0} (taggedSpec n R) A) →
    QuantumComp LocalSig.instruments.{0} (taggedSpec n R')
      (fun t ↦ {b : a.Resp // a.next b = t}) A
  | _, Cmd.prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, Cmd.query (TaggedPort.sign u m) E ℓ =>
    QuantumComp.queryBind (spec := taggedSpec n R') (TaggedPort.sign u m) E ℓ fun b ↦
      QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, Cmd.query (TaggedPort.direct i) E ℓ => tree c i E ℓ

/-- `substCmd` as a command substitution. -/
noncomputable def subst :
    CommandSubstitution (toIPFunctor LocalSig.instruments.{0} (taggedSpec n R))
      (toIPFunctor LocalSig.instruments.{0} (taggedSpec n R')) :=
  substCmd c

/-- Replace every direct call of a tagged program by its block. -/
noncomputable def translate {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A) :
    QuantumComp LocalSig.instruments.{0} (taggedSpec n R') X A :=
  IFreeM.substitute (subst c) x

private theorem tree_bind {X : QReg → Type} (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R') X t) :
    QuantumComp.bind (tree c i E ℓ) g =
      QuantumComp.bind (block c i E ℓ) fun t l ↦ g t ⟨⟨()⟩, l.1.symm⟩ :=
  QuantumComp.bind_assoc _ _ _

/-- Running the program that replaces a direct call, then a continuation. -/
theorem run_tree_bind (O : QuantumRuntime (directSpec R')) (sign : Fin n → Req → Resp)
    {X : QReg → Type} (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R') X t) :
    (runtimeOf O sign).run .instruments (QuantumComp.bind (tree c i E ℓ) g) =
      DSubInstrument.bind ((c.oracle O).queryStep i E ℓ) fun _ ↦
        (runtimeOf O sign).run .instruments (g _ ⟨⟨()⟩, rfl⟩) := by
  rw [tree_bind]
  refine (run_bind_leaf _ _ _ _).trans (congrArg (fun d ↦ DSubInstrument.bind d _) ?_)
  exact (run₂_embed O sign _ _).trans (run₂_frameBlock O (c.blk i) E ℓ)

/-- **Exact compilation.** Against any target oracle and signer, a compiled tagged program runs
as the source program against the oracle that the blocks implement. -/
theorem run_translate (O : QuantumRuntime (directSpec R')) (sign : Fin n → Req → Resp)
    {X : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A) :
    (runtimeOf O sign).run .instruments (translate c x) =
      (runtimeOf (c.oracle O) sign).run .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (QuantumRuntime.run_pure (runtimeOf O sign) _ y).trans
      (QuantumRuntime.run_pure (runtimeOf (c.oracle O) sign) _ y).symm
  | primBind _ o k ih =>
    change (runtimeOf O sign).run .instruments
      (QuantumComp.primBind o fun b ↦ translate c (k b)) = _
    rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign u m =>
      change (runtimeOf O sign).run .instruments
        (QuantumComp.queryBind (spec := taggedSpec n R') (TaggedPort.sign u m) E ℓ
          fun b ↦ translate c (k b)) = _
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | direct i =>
      refine (run_tree_bind c O sign i E ℓ _).trans ?_
      rw [QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih ())

/-- The program that replaces a direct call makes no signing request. -/
theorem logSigns_tree_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) (i : I)
    {A : QReg} (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R') X t) (log : Log n) :
    logSigns leaf (QuantumComp.bind (tree c i E ℓ) g) log =
      QuantumComp.bind (tree c i E ℓ) fun t z ↦ logSigns leaf (g t z) log := by
  rw [tree_bind]
  exact (logSigns_embed_bind leaf (frameBlock (c.blk i) E ℓ) _ log).trans
    (tree_bind c i E ℓ fun t z ↦ logSigns leaf (g t z) log).symm

/-- Compilation commutes with logging the tagged signing requests. -/
theorem logSigns_translate {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A) (log : Log n) :
    logSigns leaf (translate c x) log = translate c (logSigns leaf x log) := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign u m => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
    | direct i =>
      refine (logSigns_tree_bind c leaf i E ℓ _ log).trans
        (congrArg (QuantumComp.bind _) (funext fun t ↦ funext fun z ↦ ?_))
      obtain ⟨b, h⟩ := z
      subst h
      exact ih b.down log

theorem logged_translate {A B : QReg} {α : Type}
    (x : QComp (taggedSpec n R) A B α) : logged (translate c x) = translate c (logged x) :=
  logSigns_translate c _ x []

/-- A direct block hands control back without changing the target's signing count. -/
theorem targetBound_tree_bind {s : ℕ} {used : Fin n → ℕ} (i : I) {A : QReg}
    (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QComp (taggedSpec n R') t U (Forgery n))
    (hg : TargetBound s used (g _ ⟨⟨()⟩, rfl⟩)) :
    TargetBound s used (QuantumComp.bind (tree c i E ℓ) g) := by
  rw [tree_bind c i E ℓ g]
  refine targetBound_embed_bind (frameBlock (c.blk i) E ℓ) _ ?_
  rintro t ⟨h, _⟩
  subst h
  exact hg

/-- Compilation preserves the signing cap on the user selected at each returning leaf. -/
theorem targetBound_translate {A : QReg} {s : ℕ} {used : Fin n → ℕ}
    {x : QComp (taggedSpec n R) A U (Forgery n)} (h : TargetBound s used x) :
    TargetBound s used (translate c x) := by
  induction x using QuantumComp.inductionOn generalizing used with
  | pure _ _ => exact h
  | primBind _ o k ih => exact fun b ↦ ih b.down (h b)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign u m => exact fun b ↦ ih b.down (h b)
    | direct i =>
      refine targetBound_tree_bind c i E ℓ _ ?_
      exact ih () (h ⟨()⟩)

end Compile

variable {R : I → QReg} {R' : J → QReg} {k : ℕ} (c : QuantumGame.Compiler R R' k)

/-- The compiled tagged adversary. -/
noncomputable def compile (a : TaggedAdversary n R) : TaggedAdversary n R' :=
  fun pk ↦ Compile.translate c (a pk)

theorem compile_apply (a : TaggedAdversary n R) (pk : Fin n → PK) :
    compile c a pk = Compile.translate c (a pk) :=
  rfl

/-! ## Laws -/

/-- **Fixed-world law**: forgery, selected user and chronological tagged signing log. -/
theorem lawOf_compile (O : QuantumRuntime (directSpec R')) (h : Honest n)
    (a : TaggedAdversary n R) : lawOf O h (compile c a) = lawOf (c.oracle O) h a := by
  have e : logged (compile c a fun u ↦ (h u).pk) =
      Compile.translate c (logged (a fun u ↦ (h u).pk)) :=
    Compile.logged_translate c (a fun u ↦ (h u).pk)
  have hr : (runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
        (logged (compile c a fun u ↦ (h u).pk)) =
      (runtimeOf (c.oracle O) fun u ↦ (h u).sign).run₂ .instruments
        (logged (a fun u ↦ (h u).pk)) :=
    (congrArg (fun x ↦ (runtimeOf O fun u ↦ (h u).sign).run₂ .instruments x) e).trans
      (congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv U (Forgery n × Log n)).injective)
        (Compile.run_translate c O (fun u ↦ (h u).sign) (logged (a fun u ↦ (h u).pk))))
  let _ : MeasurableSpace (Output n) := ⊤
  exact congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init)) hr

theorem winOf_compile (O : QuantumRuntime (directSpec R')) (h : Honest n)
    (a : TaggedAdversary n R) : winOf O h (compile c a) = winOf (c.oracle O) h a := by
  rw [winOf, winOf, lawOf_compile]

/-- Compilation after sampling the target oracle. -/
theorem taggedWin_compile (μ : Distribution Ω) (O : Ω → QuantumRuntime (directSpec R'))
    (h : Ω → Honest n) (a : TaggedAdversary n R) :
    taggedWin μ O h (compile c a) = taggedWin μ (fun w ↦ c.oracle (O w)) h a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_compile c (O w) (h w) a)

/-! ## Charges -/

/-- `k` direct calls per block: a direct budget `q` becomes `k * q`. -/
theorem isChargeBound_compile_direct {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A} {q : ℕ}
    (hx : IFreeM.IsChargeBound x (charge direct) q) :
    IFreeM.IsChargeBound (Compile.translate c x) (charge direct) (k * q) :=
  IFreeM.IsChargeBound.substitute_mul (Compile.subst c) k (fun A a ↦ by
    rcases a with o | ⟨i | ⟨u, m⟩, E, ℓ⟩
    · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
    · exact (IFreeM.isChargeBound_bind
        (isChargeBound_embed_direct (isTotalQueryBound_frameBlock (c.cost i) E ℓ))
        fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by simp [charge, direct])
    · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩) hx

/-- A charge that ignores direct calls, and charges each signing request of the compiled
program at most as the source charges it, keeps its budget. -/
theorem isChargeBound_compile_sign (cost : TaggedPort n I → ℕ) (cost' : TaggedPort n J → ℕ)
    (hd : ∀ b, cost' (.direct b) = 0) (hs : ∀ u m, cost' (.sign u m) ≤ cost (.sign u m))
    {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A} {B : ℕ}
    (hx : IFreeM.IsChargeBound x (charge cost) B) :
    IFreeM.IsChargeBound (Compile.translate c x) (charge cost') B :=
  IFreeM.IsChargeBound.substitute (Compile.subst c) (fun A a ↦ by
    rcases a with o | ⟨i | ⟨u, m⟩, E, ℓ⟩
    · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
    · exact IFreeM.isChargeBound_bind (n₂ := 0)
        (isChargeBound_embed_of_direct cost' hd (frameBlock (c.blk i) E ℓ) _)
        fun _ _ ↦ IFreeM.isChargeBound_pure _ 0
    · exact ⟨hs u m, fun _ ↦ trivial⟩) hx

theorem isChargeBound_compile_signing {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A} {B : ℕ}
    (hx : IFreeM.IsChargeBound x (charge signing) B) :
    IFreeM.IsChargeBound (Compile.translate c x) (charge signing) B :=
  isChargeBound_compile_sign c signing signing (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) hx

/-- **Budgets.** `(q, B, s)` becomes `(k * q, B, s)`: the total and target signing caps
are kept. -/
theorem taggedBounded_compile {a : TaggedAdversary n R} {q B s : ℕ}
    (ha : TaggedBounded a q B s) : TaggedBounded (compile c a) (k * q) B s := fun pk ↦
  ⟨isChargeBound_compile_direct c (ha pk).1, isChargeBound_compile_signing c (ha pk).2.1,
    Compile.targetBound_translate c (ha pk).2.2⟩

/-! ## Security -/

/-- **The generic reduction.** Security against the target oracles at `k * q` direct calls gives
security against the oracles that the blocks implement at `q`, with the same total and target
signing caps. -/
theorem taggedSecure_of_compile {μ : Distribution Ω}
    {O' : Ω → QuantumRuntime (directSpec R')} {O : Ω → QuantumRuntime (directSpec R)}
    {h : Ω → Honest n} {B s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : TaggedSecure n R' μ O' h B s bound) (hO : ∀ w, c.oracle (O' w) = O w) :
    TaggedSecure n R μ O h B s fun q ↦ bound (k * q) := fun q a ha ↦ by
  have hb := hs (k * q) (compile c a) (taggedBounded_compile c ha)
  rwa [taggedWin_compile, show (fun w ↦ c.oracle (O' w)) = O from funext hO] at hb

section parallel

variable {P P' : ℕ} {R : I → QReg} {R' : J → QReg} {k : ℕ}
  (c : QuantumGame.Compiler (Parallel.reg P R) (Parallel.reg P' R') k)

theorem bounded_compile {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) :
    Bounded (compile c a) (k * q) B s :=
  taggedBounded_compile c ha

theorem sampledWin_compile (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P' R'))) (h : Ω → Honest n)
    (a : Adversary n P R) :
    sampledWin μ O h (compile c a) = sampledWin μ (fun w ↦ c.oracle (O w)) h a :=
  taggedWin_compile c μ O h a

theorem secure_of_compile {μ : Distribution Ω}
    {O' : Ω → QuantumRuntime (directSpec (Parallel.reg P' R'))}
    {O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))}
    {h : Ω → Honest n} {B s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure n P' R' μ O' h B s bound) (hO : ∀ w, c.oracle (O' w) = O w) :
    Secure n P R μ O h B s fun q ↦ bound (k * q) :=
  secure_iff_taggedSecure.2 (taggedSecure_of_compile c (secure_iff_taggedSecure.1 hs) hO)

end parallel

end leanSphincs.QuantumGame.Multi
