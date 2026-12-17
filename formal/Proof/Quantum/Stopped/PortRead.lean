module

public import Proof.Quantum.Stopped.Basic
public import Proof.Quantum.Sponge.Oracle.Hardwired.Classical
public import Proof.Quantum.Hybrid.Grade.Template

@[expose] public section

/-!
# The stopped scan as read-port program

The stopped scan of `Basic.grindR` as a program over runtime 1's ports (`hwReadSpec X Z M`): it
reads cell `z` of `h` for each address of `ds` in order through the classical read port
`readH z (upd z)`, records the pair `(z, x)` of every read, and stops on the first accepted value
(`hit x`), after the last address (all rejected), or on an empty outcome (`none`, bottom). It
returns `some` of the full transcript, rejected reads included, or `none` on bottom.

* `readCall c B`: one read port beside a held workspace register `B`.
* `ReadsFrom t W₀ m₀ W m m' x a₀`: against `spongeFnReadRuntime X Z t W₀ m₀`, from any state of
  the workspace beside the block `((), W, m)` of the classical register, `x` returns `a₀` with
  certainty, leaves the workspace untouched and moves the block to `((), W, m')`.
  `readsFrom_readCall`: a read returns the value of `overwrite W t` at its cell and updates the
  memory.
* `grindQ upd hit B ds`, `readsFrom_grindQ`: the exact law against fixed functions,
  `some (grindR hit (overwrite W t).1 ds)` with final memory `grindMem`; `readsFrom_grindQ_keep`
  for the memory-keeping update `keepUpd` (the block is unchanged).
* `isChargeBound_grindQ`, `isTotalQueryBound_grindQ`, `isChargeBound_grindQ_sponge`: at most
  `ds.length` calls, all of them read ports (no sponge call).
* `grindT good upd hit B ds = readLiftQ good (grindQ upd hit B ds)`: the template lift;
  `disc_grindT` (it never programs), `isTotalQueryBound_grindT`, `isChargeBound_grindT`.
-/

open IPFunctor Matrix
open scoped Kronecker

universe u v u₁ v₁

namespace leanSphincs.QuantumGame.Stopped

open Quantum Quantum.Sponge

/-- The total call charge is the port charge `1`. -/
theorem queryCharge_eq_portCharge {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} :
    (fun (A : QReg) (c : QuantumComp.Cmd L spec A) ↦ c.queryCharge) =
      portCharge (fun _ ↦ 1) := by
  funext A c
  cases c <;> rfl

/-- A bound on the calls of charge `1` each is a total call bound. -/
theorem isTotalQueryBound_of_portCharge {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}}
    {Ω : QReg → Type} {A : QReg} {x : QuantumComp L spec Ω A} {n : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n) : QuantumComp.IsTotalQueryBound x n :=
  (congrArg (fun c ↦ IFreeM.IsChargeBound (P := QuantumComp.toIPFunctor L spec) (X := Ω) x c n)
    queryCharge_eq_portCharge).mpr h

/-! ## The block of the classical register -/

section block

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- The column `|((), W, m)⟩` of the classical register of `spongeFnReadRuntime`. -/
def blockCol (W : Hw X Z) (m : M) : Matrix (Unit × Hw X Z × M) Unit ℂ :=
  (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ

/-- The embedding of the trivial register as the block `((), W, m)`. -/
noncomputable def blockAt (W : Hw X Z) (m : M) : MatrixMap Unit (Unit × Hw X Z × M) :=
  MatrixMap.conj (blockCol W m)

/-- A partial classical map on a basis column. -/
theorem clsMap_mul_rowAt_conjTranspose {B : Type} [Fintype B] [DecidableEq B] (p : B → Prop)
    [DecidablePred p] (φ : B → B) (b : B) :
    clsMap p φ * (rowAt b)ᴴ = if p b then (rowAt (φ b))ᴴ else 0 := by
  ext b' ⟨⟩
  by_cases hb : p b
  · simp [clsMap, rowAt, Matrix.mul_apply, hb, conjTranspose_apply]
  · simp [clsMap, rowAt, Matrix.mul_apply, hb, conjTranspose_apply]

/-- The result of a read on the block `(W, m)` against `t`: the value of `overwrite W t` at the
cell, and the memory before the read. -/
def readAnswer (t : (Z → X) × (X → Z) × (X → Z)) (W : Hw X Z) (m : M) :
    (c : HwRead X Z M) → c.Result
  | .readH z _ => (some ((overwrite W t).1 z), m)
  | .readK x _ => (some ((overwrite W t).2.1 x), m)
  | .readK' x _ => (some ((overwrite W t).2.2 x), m)

/-- The memory after a read on the block `(W, m)` against `t`. -/
def readNext (t : (Z → X) × (X → Z) × (X → Z)) (W : Hw X Z) (m : M) : HwRead X Z M → M
  | .readH z upd => upd m (some ((overwrite W t).1 z))
  | .readK x upd => upd m (some ((overwrite W t).2.1 x))
  | .readK' x upd => upd m (some ((overwrite W t).2.2 x))

/-- The results of a read have decidable equality. -/
instance readResultDecEq (c : HwRead X Z M) : DecidableEq c.Result := by
  cases c <;> exact inferInstanceAs (DecidableEq (Option _ × M))

theorem branch_pure_eq_ite {A : Type*} [Fintype A] {α : Type} [DecidableEq α] (a₀ a : α) :
    (SubInstrument.pure a₀ : SubInstrument A A α).branch a =
      if a = a₀ then LinearMap.id else 0 := by
  by_cases h : a = a₀
  · subst h
    rw [SubInstrument.branch_pure_self, ite_eq_left rfl]
  · rw [SubInstrument.branch_pure_of_ne h, ite_eq_right h]

/-- **A read on the block `(W, m)`** returns `readAnswer` and moves the block to the memory
`readNext`. -/
theorem fnReadKraus_mul_blockCol (t : (Z → X) × (X → Z) × (X → Z)) (W : Hw X Z) (m : M)
    (c : HwRead X Z M) (r : c.Result) :
    fnReadKraus t c r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ blockCol W m) =
      if r = readAnswer t W m c then (1 : Matrix Unit Unit ℂ) ⊗ₖ blockCol W (readNext t W m c)
      else 0 := by
  cases c with
  | readH z upd =>
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ clsMap (fun u : Unit × Hw X Z × M ↦
        u.2.2 = r.2 ∧ r.1 = some ((overwrite u.2.1 t).1 z))
        (fun u ↦ (u.1, u.2.1, upd r.2 r.1))) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ blockCol W m) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, blockCol, clsMap_mul_rowAt_conjTranspose]
    by_cases h : r = (some ((overwrite W t).1 z), m)
    · subst h
      simp [readAnswer, readNext, blockCol]
    · have h' : ¬ (m = r.2 ∧ r.1 = some ((overwrite W t).1 z)) := fun h' ↦
        h (Prod.ext h'.2 h'.1.symm)
      simp [readAnswer, h, h']
  | readK x upd =>
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ clsMap (fun u : Unit × Hw X Z × M ↦
        u.2.2 = r.2 ∧ r.1 = some ((overwrite u.2.1 t).2.1 x))
        (fun u ↦ (u.1, u.2.1, upd r.2 r.1))) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ blockCol W m) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, blockCol, clsMap_mul_rowAt_conjTranspose]
    by_cases h : r = (some ((overwrite W t).2.1 x), m)
    · subst h
      simp [readAnswer, readNext, blockCol]
    · have h' : ¬ (m = r.2 ∧ r.1 = some ((overwrite W t).2.1 x)) := fun h' ↦
        h (Prod.ext h'.2 h'.1.symm)
      simp [readAnswer, h, h']
  | readK' x upd =>
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ clsMap (fun u : Unit × Hw X Z × M ↦
        u.2.2 = r.2 ∧ r.1 = some ((overwrite u.2.1 t).2.2 x))
        (fun u ↦ (u.1, u.2.1, upd r.2 r.1))) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ blockCol W m) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, blockCol, clsMap_mul_rowAt_conjTranspose]
    by_cases h : r = (some ((overwrite W t).2.2 x), m)
    · subst h
      simp [readAnswer, readNext, blockCol]
    · have h' : ¬ (m = r.2 ∧ r.1 = some ((overwrite W t).2.2 x)) := fun h' ↦
        h (Prod.ext h'.2 h'.1.symm)
      simp [readAnswer, h, h']

end block

/-! ## One read port -/

section call

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- The workspace `B` as the trivial register of a read port beside `B`. -/
def readSplit (c : HwRead X Z M) (B : QReg) : B ≃ (hwReadSpec X Z M).In (.inr c) × B :=
  (Equiv.uniqueProd B Unit).symm

/-- The trivial register of a read port beside `B` as `B`. -/
def readJoin (c : HwRead X Z M) (B : QReg) : (hwReadSpec X Z M).Out (.inr c) × B ≃ B :=
  Equiv.uniqueProd B Unit

/-- **One read port beside a workspace `B`**: relabel `B` as the port's trivial register beside
`B`, call the port, relabel back, and return the read's result. -/
noncomputable def readCall (c : HwRead X Z M) (B : QReg) :
    QComp (hwReadSpec X Z M) B B c.Result :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := hwReadSpec X Z M) (.inr c) B
      (readSplit c B)).bind fun r ↦
    (QComp.act (A := QReg.of ((hwReadSpec X Z M).Out (.inr c) × B)) (B := B)
      (SubInstrument.relabel (readJoin c B))).bind fun _ ↦ QuantumComp₂.pure r

/-- A read call is one call of its port. -/
theorem isChargeBound_readCall (κ : (hwReadSpec X Z M).Port → ℕ) (c : HwRead X Z M) (B : QReg) :
    IFreeM.IsChargeBound (readCall c B) (portCharge κ) (κ (.inr c)) := by
  refine (IFreeM.isChargeBound_liftBind_iff
    (P := QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))
    (c := portCharge κ) _ _ _).2 ⟨le_rfl, fun r ↦ ?_⟩
  exact (IFreeM.isChargeBound_liftBind_iff
    (P := QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))
    (c := portCharge κ) _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩

/-- Relabellings that compose to the identity, around the identity, are the identity. -/
theorem relabel_comp_id_comp {P Q S : Type} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype S] [DecidableEq S] (e₁ : P ≃ Q) (e₂ : Q ≃ S) (e₃ : S ≃ P)
    (h : ∀ p, e₃ (e₂ (e₁ p)) = p) :
    (SubInstrument.relabel e₃).branch () ∘ₗ ((SubInstrument.relabel e₂).branch () ∘ₗ
      LinearMap.id) ∘ₗ (SubInstrument.relabel e₁).branch () = LinearMap.id := by
  have h' : ∀ x, e₁.symm (e₂.symm (e₃.symm x)) = x := fun x ↦ by
    rw [← h (e₁.symm (e₂.symm (e₃.symm x)))]
    simp
  refine LinearMap.ext fun ρ ↦ ?_
  ext x y
  simp [SubInstrument.relabel_branch_apply, h']

/-- Relabellings around the zero map are the zero map. -/
theorem relabel_comp_zero_comp {P Q Q' S T : Type} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] (e₁ : P ≃ Q) (e₂ : Q' ≃ S) (e₃ : S ≃ T) :
    (SubInstrument.relabel e₃).branch () ∘ₗ ((SubInstrument.relabel e₂).branch () ∘ₗ
      (0 : MatrixMap Q Q')) ∘ₗ (SubInstrument.relabel e₁).branch () = 0 := by
  simp

/-- The run of a read-style call: a call of port `i` beside `B`, a relabelling back to `B`, and
the call's result. -/
theorem run₂_query_relabel {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    (i : spec.Port) (B : QReg) (ℓ : B ≃ spec.In i × B) (e : spec.Out i × B ≃ B) :
    R.run₂ .instruments ((QuantumComp₂.query (L := LocalSig.instruments.{0}) i B ℓ).bind fun r ↦
      (QComp.act (A := QReg.of (spec.Out i × B)) (B := B) (SubInstrument.relabel e)).bind
        fun _ ↦ QuantumComp₂.pure r) =
      (R.queryStep i B ℓ).bind fun r ↦
        ((SubInstrument.relabel e).frame R.D).bind fun _ ↦ SubInstrument.pure r := by
  simp only [QuantumRuntime.run₂_query_bind, QuantumRuntime.run₂_act_bind,
    QuantumRuntime.run₂_pure]

variable [AddCommGroup X] [AddCommGroup Z]

/-- **A program with a certain result on the block.** Against `spongeFnReadRuntime X Z t W₀ m₀`,
from any state of the workspace `B` beside the block `((), W, m)` of the classical register, `x`
returns `a₀`, leaves the workspace untouched, moves the block to `((), W, m')`, and returns
nothing else. -/
def ReadsFrom (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M) (W : Hw X Z) (m m' : M)
    {B : QReg} {α : Type} (x : QComp (hwReadSpec X Z M) B B α) (a₀ : α) : Prop :=
  ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a₀ ∘ₗ
      (blockAt W m).amplifyLeft B = (blockAt W m').amplifyLeft B ∧
    ∀ a ≠ a₀, ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a ∘ₗ
      (blockAt W m).amplifyLeft B = 0

variable {t : (Z → X) × (X → Z) × (X → Z)} {W₀ W : Hw X Z} {m₀ : M} {B : QReg}

theorem readsFrom_pure {α : Type} (m : M) (a : α) :
    ReadsFrom t W₀ m₀ W m m (QuantumComp₂.pure a : QComp (hwReadSpec X Z M) B B α) a := by
  refine ⟨?_, fun a' ha' ↦ ?_⟩
  · rw [QuantumRuntime.run₂_pure, SubInstrument.branch_pure_self]
    exact LinearMap.id_comp _
  · rw [QuantumRuntime.run₂_pure, SubInstrument.branch_pure_of_ne ha']
    exact LinearMap.zero_comp _

theorem ReadsFrom.bind {α β : Type} {m m' m'' : M} {x : QComp (hwReadSpec X Z M) B B α} {a₀ : α}
    {k : α → QComp (hwReadSpec X Z M) B B β} {b₀ : β} (hx : ReadsFrom t W₀ m₀ W m m' x a₀)
    (hk : ReadsFrom t W₀ m₀ W m' m'' (k a₀) b₀) : ReadsFrom t W₀ m₀ W m m'' (x.bind k) b₀ := by
  have key : ∀ c, ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (x.bind k)).branch c ∘ₗ
      (blockAt W m).amplifyLeft B =
      ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (k a₀)).branch c ∘ₗ
        (blockAt W m').amplifyLeft B := by
    intro c
    refine LinearMap.ext fun ρ ↦ ?_
    have h₀ : ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a₀
        ((blockAt W m).amplifyLeft B ρ) = (blockAt W m').amplifyLeft B ρ :=
      LinearMap.congr_fun hx.1 ρ
    have h₁ : ∀ a ≠ a₀, ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a
        ((blockAt W m).amplifyLeft B ρ) = 0 := fun a ha ↦ LinearMap.congr_fun (hx.2 a ha) ρ
    change ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (x.bind k)).branch c
        ((blockAt W m).amplifyLeft B ρ) =
      ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (k a₀)).branch c
        ((blockAt W m').amplifyLeft B ρ)
    rw [QuantumRuntime.run₂_bind]
    erw [DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single a₀ fun a ha ↦ by erw [h₁ a ha, map_zero]]
    erw [h₀]
  exact ⟨(key b₀).trans hk.1, fun c hc ↦ (key c).trans (hk.2 c hc)⟩

theorem ReadsFrom.map {α β : Type} {m m' : M} {x : QComp (hwReadSpec X Z M) B B α} {a₀ : α}
    (hx : ReadsFrom t W₀ m₀ W m m' x a₀) (f : α → β) :
    ReadsFrom t W₀ m₀ W m m' (x.map f) (f a₀) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact hx.bind (readsFrom_pure m' (f a₀))

/-- **A read returns its answer with certainty on the block** and moves the memory to
`readNext`. -/
theorem readsFrom_readCall (m : M) (c : HwRead X Z M) (B : QReg) :
    ReadsFrom t W₀ m₀ W m (readNext t W m c) (readCall c B) (readAnswer t W m c) := by
  set V := blockAt (M := M) W m
  set V' := blockAt (M := M) W (readNext t W m c)
  set R := spongeFnReadRuntime X Z t W₀ m₀
  set a₀ := readAnswer t W m c
  have hstep : DSubInstrument.Intertwines (V.amplifyLeft Unit) (fun _ ↦ V'.amplifyLeft Unit)
      (SubInstrument.pure a₀ : SubInstrument (Unit × Unit) (Unit × Unit) c.Result)
      (R.step (.inr c)) := fun a ↦ by
    change MatrixMap.conj (fnReadKraus t c a) ∘ₗ (MatrixMap.conj (blockCol W m)).amplifyLeft Unit =
      _ ∘ₗ _
    rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, fnReadKraus_mul_blockCol t W m c a,
      branch_pure_eq_ite]
    by_cases ha : a = a₀
    · rw [ite_eq_left ha, ite_eq_left ha, LinearMap.comp_id, ← MatrixMap.amplifyLeft_conj]
      rfl
    · rw [ite_eq_right ha, ite_eq_right ha, MatrixMap.conj_zero, LinearMap.comp_zero]
  have hq : DSubInstrument.Intertwines (V.amplifyLeft B) (fun _ ↦ V'.amplifyLeft (Unit × B))
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn (readSplit c B) Unit)).bind
        fun _ ↦ ((SubInstrument.pure a₀ : SubInstrument (Unit × Unit) (Unit × Unit) c.Result).frame
          B).bind fun r ↦ (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit Unit B)).bind
            fun _ ↦ SubInstrument.pure r)
      (R.queryStep (.inr c) B (readSplit c B)) :=
    (QuantumRuntime.intertwines_relabel_queryEquivIn V (readSplit c B)).bind
      fun _ ↦ (hstep.frame B).bind fun r ↦
        (QuantumRuntime.intertwines_relabel_queryEquivOut V' Unit B).bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V'.amplifyLeft (Unit × B)) r
  have hR : R.run₂ .instruments (readCall c B) =
      (R.queryStep (.inr c) B (readSplit c B)).bind fun r ↦
        ((SubInstrument.relabel (readJoin c B)).frame R.D).bind fun _ ↦
          SubInstrument.pure r := by
    exact run₂_query_relabel R (.inr c) B (readSplit c B) (readJoin c B)
  have hrun : DSubInstrument.Intertwines (V.amplifyLeft B) (fun _ ↦ V'.amplifyLeft B)
      (((SubInstrument.relabel (QuantumRuntime.queryEquivIn (readSplit c B) Unit)).bind
        fun _ ↦ ((SubInstrument.pure a₀ : SubInstrument (Unit × Unit) (Unit × Unit)
          c.Result).frame B).bind fun r ↦
            (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit Unit B)).bind
              fun _ ↦ SubInstrument.pure r).bind fun r ↦
        ((SubInstrument.relabel (readJoin c B)).frame Unit).bind fun _ ↦
          SubInstrument.pure r)
      (R.run₂ .instruments (readCall c B)) := by
    rw [hR]
    exact hq.bind fun r ↦
      (DSubInstrument.Intertwines.frame_amplifyLeft
        (SubInstrument.relabel (readJoin c B)) V').bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V'.amplifyLeft B) r
  have hbr : ∀ a, (R.run₂ .instruments (readCall c B)).branch a ∘ₗ V.amplifyLeft B =
      V'.amplifyLeft B ∘ₗ (if a = a₀ then LinearMap.id else 0) := by
    intro a
    refine (hrun a).trans ?_
    congr 1
    have hJ : ((SubInstrument.relabel (readJoin c B)).frame Unit).branch () =
        (SubInstrument.relabel ((readJoin c B).prodCongr (Equiv.refl Unit))).branch () :=
      congrArg (fun p ↦ DSubInstrument.branch p ()) (SubInstrument.frame_relabel _ Unit)
    erw [DSubInstrument.branch_bind_bind_unit_ret, hJ, DSubInstrument.branch_bind_unit,
      DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.branch_frame_apply,
      branch_pure_eq_ite]
    by_cases ha : a = a₀
    · erw [ite_eq_left ha, ite_eq_left ha, MatrixMap.amplify_id]
      exact relabel_comp_id_comp _ _ _ fun _ ↦ rfl
    · erw [ite_eq_right ha, ite_eq_right ha, MatrixMap.amplify_zero]
      exact relabel_comp_zero_comp _ _ _
  refine ⟨(hbr a₀).trans ?_, fun a ha ↦ (hbr a).trans ?_⟩
  · rw [ite_eq_left rfl]
    exact LinearMap.comp_id _
  · rw [ite_eq_right ha]
    exact LinearMap.comp_zero _

end call

/-! ## The stopped scan -/

section scan

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- The memory update that keeps the memory. -/
def keepUpd (_ : Z) (m : M) (_ : Option X) : M :=
  m

/-- After reading `x` at `z`: stop on bottom (`none`) or on acceptance, else record `(z, x)` and
continue with `rest`. -/
noncomputable def grindK (hit : X → Bool) {B : QReg} (z : Z)
    (rest : QComp (hwReadSpec X Z M) B B (Option (List (Z × X)))) :
    Option X → QComp (hwReadSpec X Z M) B B (Option (List (Z × X)))
  | none => QuantumComp₂.pure none
  | some x => if hit x then QuantumComp₂.pure (some [(z, x)])
      else rest.bind fun l ↦ QuantumComp₂.pure (l.map ((z, x) :: ·))

/-- **The stopped scan through read ports.** Read `h` at each address of `ds` in order through
`readH z (upd z)`; stop on the first accepted value, after the last address, or on bottom. The
result is the transcript of `grindR`, every visited cell included (`none` on bottom). -/
noncomputable def grindQ (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg) :
    List Z → QComp (hwReadSpec X Z M) B B (Option (List (Z × X)))
  | [] => QuantumComp₂.pure (some [])
  | z :: zs => (readCall (.readH z (upd z)) B).bind fun r ↦ grindK hit z (grindQ upd hit B zs) r.1

/-- The memory after the stopped scan of `read`. -/
def grindMem (upd : Z → M → Option X → M) (hit : X → Bool) (read : Z → X) : List Z → M → M
  | [], m => m
  | z :: zs, m => if hit (read z) then upd z m (some (read z))
      else grindMem upd hit read zs (upd z m (some (read z)))

theorem grindMem_keepUpd (hit : X → Bool) (read : Z → X) (ds : List Z) (m : M) :
    grindMem keepUpd hit read ds m = m := by
  induction ds with
  | nil => rfl
  | cons z zs ih =>
    rw [grindMem.eq_2]
    split <;> simp [keepUpd, ih]

/-! ### Calls -/

/-- The scan is within any charge that charges each read of `h` at most `n`: `n` per address. -/
theorem isChargeBound_grindQ (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg)
    (κ : (hwReadSpec X Z M).Port → ℕ) (n : ℕ)
    (hκ : ∀ (z : Z) (u : M → Option X → M), κ (.inr (.readH z u)) ≤ n) (ds : List Z) :
    IFreeM.IsChargeBound (grindQ upd hit B ds) (portCharge κ) (n * ds.length) := by
  induction ds with
  | nil => exact IFreeM.isChargeBound_pure _ _
  | cons z zs ih =>
    rw [grindQ.eq_2]
    refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind
      (isChargeBound_readCall κ (.readH z (upd z)) B) fun r ↦ ?_)
      (show κ (.inr (.readH z (upd z))) + n * zs.length ≤ n * (z :: zs).length by
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add_left (hκ z (upd z)) _)
    rcases r with ⟨_ | x, m⟩
    · exact IFreeM.isChargeBound_pure _ _
    · change IFreeM.IsChargeBound (if hit x then QuantumComp₂.pure (some [(z, x)])
          else (grindQ upd hit B zs).bind fun l ↦
            QuantumComp₂.pure (l.map ((z, x) :: ·))) (portCharge κ) _
      cases hit x
      · have hb : IFreeM.IsChargeBound ((grindQ upd hit B zs).bind fun l ↦
            QuantumComp₂.pure (l.map ((z, x) :: ·)) : QComp (hwReadSpec X Z M) B B _)
            (portCharge κ) (n * zs.length + 0) :=
          FreeM₂.isChargeBound_bind ih fun _ ↦ IFreeM.isChargeBound_pure _ _
        exact hb.mono (Nat.add_zero _).le
      · exact IFreeM.isChargeBound_pure _ _

/-- **At most `ds.length` calls.** -/
theorem isTotalQueryBound_grindQ (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg)
    (ds : List Z) : QuantumComp.IsTotalQueryBound (grindQ upd hit B ds) ds.length :=
  isTotalQueryBound_of_portCharge
    ((isChargeBound_grindQ upd hit B _ 1 (fun _ _ ↦ le_rfl) ds).mono (Nat.one_mul _).le)

/-- **No sponge call**: the scan calls only read ports. -/
theorem isChargeBound_grindQ_sponge (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg)
    (ds : List Z) :
    IFreeM.IsChargeBound (grindQ upd hit B ds)
      (portCharge fun i : (hwReadSpec X Z M).Port ↦ if hwCls (.inl i) then 0 else 1) 0 := by
  exact (isChargeBound_grindQ upd hit B _ 0 (fun _ _ ↦ by simp [hwCls]) ds).mono
    (Nat.zero_mul _).le

/-! ### The exact law against fixed functions -/

variable [AddCommGroup X] [AddCommGroup Z]

/-- **The stopped scan is `grindR` against fixed functions.** Against
`spongeFnReadRuntime X Z t W₀ m₀`, from any workspace state beside the block `((), W, m)`, the
scan returns `some (grindR hit (overwrite W t).1 ds)` with certainty, leaves the workspace, and
moves the memory to `grindMem`. -/
theorem readsFrom_grindQ (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M) (W : Hw X Z)
    (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg) (ds : List Z) (m : M) :
    ReadsFrom t W₀ m₀ W m (grindMem upd hit (overwrite W t).1 ds m) (grindQ upd hit B ds)
      (some (grindR hit (overwrite W t).1 ds)) := by
  induction ds generalizing m with
  | nil => exact readsFrom_pure m _
  | cons z zs ih =>
    rw [grindQ.eq_2]
    refine (readsFrom_readCall m (.readH z (upd z)) B).bind ?_
    change ReadsFrom t W₀ m₀ W (upd z m (some ((overwrite W t).1 z)))
      (grindMem upd hit (overwrite W t).1 (z :: zs) m)
      (grindK hit z (grindQ upd hit B zs) (some ((overwrite W t).1 z)))
      (some (grindR hit (overwrite W t).1 (z :: zs)))
    rw [grindMem.eq_2, grindR.eq_2]
    cases h : hit ((overwrite W t).1 z)
    · simp only [grindK, h, Bool.false_eq_true, ↓reduceIte]
      exact (ih _).bind (readsFrom_pure _ _)
    · simp only [grindK, h, ↓reduceIte]
      exact readsFrom_pure _ _

/-- **The memory-keeping scan is `grindR` with the block unchanged**, from any workspace state and
any block `((), W, m)`. -/
theorem readsFrom_grindQ_keep (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M)
    (W : Hw X Z) (hit : X → Bool) (B : QReg) (ds : List Z) (m : M) :
    ReadsFrom t W₀ m₀ W m m (grindQ keepUpd hit B ds) (some (grindR hit (overwrite W t).1 ds)) := by
  have h := readsFrom_grindQ t W₀ m₀ W keepUpd hit B ds m
  rwa [grindMem_keepUpd] at h

/-- **The fixed-assignment run.** On the runtime's own initial block `((), W₀, m₀)`, the
memory-keeping scan returns `some (grindR hit (overwrite W₀ t).1 ds)` with certainty and
changes nothing else. -/
theorem run₂_grindQ_keep (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M)
    (hit : X → Bool) (B : QReg) (ds : List Z) (a : Option (List (Z × X))) :
    ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (grindQ keepUpd hit B ds)).branch a ∘ₗ
        (blockAt W₀ m₀).amplifyLeft B =
      if a = some (grindR hit (overwrite W₀ t).1 ds) then (blockAt W₀ m₀).amplifyLeft B
      else 0 := by
  have h := readsFrom_grindQ_keep t W₀ m₀ W₀ hit B ds m₀
  split
  · subst_vars
    exact h.1
  · exact h.2 a ‹_›

end scan

/-! ## The template lift -/

section template

open Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  (good : LazyProg X Z S D → Prop)

/-- The stopped scan as a template (`readLiftQ`): the reads lifted to the memory with the label. -/
noncomputable def grindT (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg) (ds : List Z) :
    QComp (tmplSpec X Z S D M good) B B (Option (List (Z × X))) :=
  readLiftQ good (grindQ upd hit B ds)

/-- **The lifted scan reveals before it programs**: it never programs. -/
theorem disc_grindT (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg) (ds : List Z)
    (T : Finset S) : Disc (grindT good upd hit B ds) T :=
  disc_readLift (grindQ upd hit B ds) T

/-- The template port of a read-signature port. -/
def liftPort : (hwReadSpec X Z M).Port → (tmplSpec X Z S D M good).Port
  | .inl i => .inl (.inl (.inl i))
  | .inr c => .inl (.inl (.inr ⟨liftRead c, readMono_liftRead c⟩))

/-- The lifted scan is within any template charge that charges each lifted read of `h` at most
`n`: `n` per address. -/
theorem isChargeBound_grindT (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg)
    (κ : (tmplSpec X Z S D M good).Port → ℕ) (n : ℕ)
    (hκ : ∀ (z : Z) (u : M → Option X → M), κ (liftPort good (.inr (.readH z u))) ≤ n)
    (ds : List Z) :
    IFreeM.IsChargeBound (grindT good upd hit B ds) (portCharge κ) (n * ds.length) := by
  refine IFreeM.IsChargeBound.mapLens (readLens good) ?_
  have hc : (fun s a ↦
      portCharge κ s ((readLens (L := LocalSig.instruments.{0}) good).toFunA s a)) =
      portCharge (fun i ↦ κ (liftPort good i)) := by
    funext s a
    rcases a with o | ⟨i | c, E, ℓ⟩ <;> rfl
  exact (congrArg (fun c ↦ IFreeM.IsChargeBound
    (P := QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))
    (X := QuantumComp₂.Leaf B (Option (List (Z × X)))) (grindQ upd hit B ds) c (n * ds.length))
    hc).mpr (isChargeBound_grindQ upd hit B _ n hκ ds)

/-- **The lifted scan makes at most `ds.length` calls.** -/
theorem isTotalQueryBound_grindT (upd : Z → M → Option X → M) (hit : X → Bool) (B : QReg)
    (ds : List Z) : QuantumComp.IsTotalQueryBound (grindT good upd hit B ds) ds.length :=
  isTotalQueryBound_of_portCharge
    ((isChargeBound_grindT good upd hit B _ 1 (fun _ _ ↦ le_rfl) ds).mono (Nat.one_mul _).le)

end template

end leanSphincs.QuantumGame.Stopped
