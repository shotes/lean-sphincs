module

public import Proof.Qrpm.Assembly.DeployProg
public import Proof.Qrpm.Assembly.TrialAsk
public import Proof.Qrom.Assembly.CommitReadTail
public import Proof.Quantum.StaticWave.Triple

@[expose] public section

/-!
# Reads of all three channels on a fixed triple sector

The comparison runtime `runtimeR`, a registry `B` of cells of `h`, `k`, `k'`, and a table
`t = (h, k, k')`.

* **The erased label** (`eraseB`): the label `(databases, hardwired cells)` with the database cells
  of `B` erased in all three channels. A read of a cell of `B` keeps it (`moves_readB`, `runsB_read`);
  stamping commutes with the erasure (`eraseB_stamp3`), so every installation keeps its exact stamp
  on the erased label (`runsB_of_runs`).
* **The invariant** (`Inv3 B t`): fixed by the decompressed projector of the triple sector
  `secSet3 B t`, and no cell of `B` hardwired on the support. Reads, record ports, framed local
  instruments, returns and `bind` keep it (`Keeps3`).
* **Determinism** (`run_read_eq_zero`): on the invariant, a realized read of a cell of `B` has zero
  branch at every outcome whose value is not the value of `t` at the cell (`Held`). Continuations
  that agree on the held outcomes give the same branches (`bind_branch_held`).
-/

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Matrix IPFunctor StaticWave StaticWave.Triple GraphSigner _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Qrom.Assembly.Deploy
open Stopped (readCall)
open Qrom.Assembly.CommitRead (Returns returns_pure Returns.bind_all bind_branch_congr
  conj_tsum_of_fixed movesL_queryStep Moves.map')
open scoped ENNReal Kronecker ComplexOrder

/-! ## Erasing the registry, and the cells of reads -/

section erase

variable {X Z : Type} [DecidableEq X] [DecidableEq Z]

/-- The label with the database cells of `B` erased, in all three channels. -/
def eraseB (B : Registry X Z) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  ((fun z ↦ if z ∈ B.1 then none else c.1.1 z, fun x ↦ if x ∈ B.2.1 then none else c.1.2.1 x,
    fun x ↦ if x ∈ B.2.2 then none else c.1.2.2 x), c.2)

/-- **Stamping commutes with the erasure.** -/
theorem eraseB_stamp3 (B : Registry X Z) (cs : List (HwProg X Z)) (F : Hw X Z)
    (c : DbReg X Z × Hw X Z) : eraseB B (stamp3 cs F c) = stamp3 cs F (eraseB B c) := by
  refine Prod.ext (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (funext fun x ↦ ?_))) rfl <;> simp only [eraseB, stamp3] <;> split_ifs <;> rfl

/-- No cell of `B` is hardwired in `W`. -/
def OffW (B : Registry X Z) (W : Hw X Z) : Prop :=
  (∀ z ∈ B.1, W.1 z = none) ∧ (∀ x ∈ B.2.1, W.2.1 x = none) ∧ ∀ x ∈ B.2.2, W.2.2 x = none

private theorem none_of_within {Y : Type} {w f : Option Y} (hs : ∀ v, w = some v → f = some v)
    (h : f = none) : w = none := by
  cases hw : w with
  | none => rfl
  | some v =>
    have e := hs v hw
    rw [h] at e
    cases e

/-- **Hardwired cells inside a frozen register off `B` are off `B`.** -/
theorem offW_of_within {B : Registry X Z} {W F : Hw X Z} (hW : Within W F) (hF : OffW B F) :
    OffW B W :=
  ⟨fun z hz ↦ none_of_within (hW.1 z) (hF.1 z hz),
    fun x hx ↦ none_of_within (hW.2.1 x) (hF.2.1 x hx),
    fun x hx ↦ none_of_within (hW.2.2 x) (hF.2.2 x hx)⟩

variable {M : Type}

/-- The cell of a read lies in `B`. -/
def InB (B : Registry X Z) : HwRead X Z M → Prop
  | .readH z _ => z ∈ B.1
  | .readK x _ => x ∈ B.2.1
  | .readK' x _ => x ∈ B.2.2

/-- The outcome of a read holds the value of `t` at its cell. -/
def Held (t : (Z → X) × (X → Z) × (X → Z)) : (c : HwRead X Z M) → c.Result → Prop
  | .readH z _, r => r.1 = some (t.1 z)
  | .readK x _, r => r.1 = some (t.2.1 x)
  | .readK' x _, r => r.1 = some (t.2.2 x)

theorem free_of_offW {B : Registry X Z} {c : HwRead X Z M} (hc : InB B c) {b : Hw X Z × M}
    (h : OffW B b.1) : c.Free b := by
  cases c with
  | readH z _ => exact h.1 z hc
  | readK x _ => exact h.2.1 x hc
  | readK' x _ => exact h.2.2 x hc

variable {S : Type}

theorem inB_liftRead {B : Registry X Z} {c : HwRead X Z M} (hc : InB B c) :
    InB B (liftRead (S := S) c) := by
  cases c <;> exact hc

theorem held_liftRead {t : (Z → X) × (X → Z) × (X → Z)} (c : HwRead X Z M)
    (r : (liftRead (S := S) c).Result) : Held t (liftRead (S := S) c) r ↔ Held t c (Qrpm.Trial.unlift c r) := by
  cases c <;> exact Iff.rfl

end erase

/-! ## The invariant -/

section inv

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z))

/-- **The invariant**: fixed by the triple sector of `t` on `B`, no cell of `B` hardwired. -/
def Inv3 {A : Type} [Fintype A] [DecidableEq A] (σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    Prop :=
  MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj (secSet3 M B t)) σ = σ ∧
    QuerySupportedOn (fun a : A × HwReg X Z M ↦ a.2) {s | OffW B s.2.1} σ

variable {B t} {A A' C : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype C] [DecidableEq C] {α β : Type}

theorem Inv3.zero : Inv3 (M := M) B t (0 : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :=
  ⟨map_zero _, querySupportedOn_zero _ _⟩

theorem Inv3.tsum {ι : Type} {f : ι → Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hf : ∀ i, Inv3 B t (f i)) : Inv3 B t (∑' i, f i) := by
  refine ⟨conj_tsum_of_fixed _ (fun i ↦ (hf i).1) ?_, QuerySupportedOn.tsum fun i ↦ (hf i).2⟩
  by_cases hs : Summable f
  · exact .inl hs
  · exact .inr ⟨hs, hs⟩

variable (B t) in
/-- Every branch of `d` keeps the invariant. -/
def Keeps3 (d : SubInstrument (A × HwReg X Z M) (A' × HwReg X Z M) α) : Prop :=
  ∀ a σ, Inv3 B t σ → Inv3 B t (d.branch a σ)

theorem Keeps3.bind {d : SubInstrument (A × HwReg X Z M) (A' × HwReg X Z M) α}
    {k : α → SubInstrument (A' × HwReg X Z M) (C × HwReg X Z M) β} (hd : Keeps3 B t d)
    (hk : ∀ a, Keeps3 B t (k a)) : Keeps3 B t (d.bind k) := fun c σ hσ ↦ by
  erw [DSubInstrument.branch_bind_apply]
  exact Inv3.tsum fun a ↦ hk a c _ (hd a σ hσ)

theorem keeps3_pure (a : α) :
    Keeps3 B t (SubInstrument.pure a : SubInstrument (A × HwReg X Z M) (A × HwReg X Z M) α) :=
  fun a' σ hσ ↦ by
    by_cases ha : a' = a
    · subst ha
      rw [SubInstrument.branch_pure_self]
      exact hσ
    · rw [SubInstrument.branch_pure_of_ne ha, LinearMap.zero_apply]
      exact Inv3.zero

theorem keeps3_frame (p : SubInstrument A A' α) : Keeps3 B t (p.frame (HwReg X Z M)) :=
  fun a σ hσ ↦ by
    refine ⟨?_, ?_⟩
    · have e := LinearMap.congr_fun (MatrixMap.amplify_comp_amplifyLeft (p.branch a)
        (MatrixMap.conj (hwDecProj (secSet3 M B t)))) σ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
        MatrixMap.amplifyLeft_conj, hσ.1] at e
      erw [DSubInstrument.branch_frame_apply]
      exact e.symm
    · erw [DSubInstrument.branch_frame_apply]
      exact hσ.2.amplify_snd (q := fun s : HwReg X Z M ↦ s) _

end inv

/-! ## Ports on the comparison runtime -/

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) {A E : QReg}

/-- A call of a port off `B` whose step keeps the hardwired cells off `B` keeps the invariant. -/
theorem keeps3_queryStep {i : (recHwSpec X Z S M).Port} (hi : OffTriple (Finset S × M) B i)
    (hstep : ∀ r (σ : Matrix (((recHwSpec X Z S M).In i) × HwReg X Z (Finset S × M))
        (((recHwSpec X Z S M).In i) × HwReg X Z (Finset S × M)) ℂ),
      QuerySupportedOn (fun a : _ × HwReg X Z (Finset S × M) ↦ a.2) {s | OffW B s.2.1} σ →
      QuerySupportedOn (fun a : _ × HwReg X Z (Finset S × M) ↦ a.2) {s | OffW B s.2.1}
        (((runtimeR (X := X) (Z := Z) m₀).step i).branch r σ))
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E) :
    Keeps3 B t ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ) := fun r σ hσ ↦ by
  refine ⟨?_, ?_⟩
  · have e := runtimeR_queryStep_conj_hwDecProj3 m₀ (secSet3 (Finset S × M) B t)
      (on_secEvent3 B t) (fun _ ↦ Iff.rfl) hi E ℓ r σ
    rw [hσ.1] at e
    exact e.symm
  · exact querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) i r
      (fun σ hσ ↦ hstep r σ hσ) E ℓ hσ.2

/-- **A read keeps the invariant.** -/
theorem keeps3_read (c : HwRead X Z (Finset S × M))
    (ℓ : A ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr c))) × E) :
    Keeps3 B t ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inr c))) E ℓ) := by
  refine keeps3_queryStep m₀ B t (i := .inl (.inl (.inr c))) trivial (fun r σ hσ ↦ ?_) ℓ
  rw [show ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inr c)))).branch r =
    MatrixMap.conj (hwReadKraus c r) from spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r]
  refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
  obtain ⟨u', s'⟩ := m'
  obtain ⟨u, s⟩ := m
  cases u; cases u'
  change OffW B s'.2.1
  rw [Qrpm.Trial.kraus_hw hK]
  exact hm

/-- **A record port keeps the invariant.** -/
theorem keeps3_record (U : Finset S) (ℓ : A ≃ (recHwSpec X Z S M).In (.inr U) × E) :
    Keeps3 B t ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr U) E ℓ) := by
  refine keeps3_queryStep m₀ B t (i := .inr U) trivial (fun r σ hσ ↦ ?_) ℓ
  rw [show ((runtimeR (X := X) (Z := Z) m₀).step (.inr U)).branch r =
    MatrixMap.conj (recKraus U r) from recStep_branch U r]
  refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
  obtain ⟨u', s'⟩ := m'
  obtain ⟨u, s⟩ := m
  change OffW B s'.2.1
  rw [_root_.Quantum.Xmss.Assembly.recKraus_ne_zero hK]
  exact hm

/-- **A read of a cell of `B` is deterministic on the invariant.** -/
theorem read_eq_zero (c : HwRead X Z (Finset S × M)) (hc : InB B c) (r : c.Result)
    (hr : ¬Held t c r) (ℓ : A ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr c))) × E)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) :
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inr c))) E ℓ).branch r ρ = 0 := by
  have hfree : QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M) ↦ a.2.2) {b | c.Free b} ρ :=
    hρ.2.imp fun _ ha ↦ free_of_offW hc ha
  have hout : ∀ D, c.Hit r D → ¬SecEvent3 B t D := by
    cases c with
    | readH z u => exact hout_readH hc u r hr
    | readK x u => exact hout_readK hc u r hr
    | readK' x u => exact hout_readK' hc u r hr
  have e := runtimeR_queryStep_read_conj_hwDecProj_eq_zero m₀ (secSet3 (Finset S × M) B t)
    (SecEvent3 B t) (fun _ ↦ Iff.rfl) c r hout E ℓ ρ hfree
  rwa [hρ.1] at e

/-! ### The erased label -/

private theorem eq_of_one_ne' {n : Type} [DecidableEq n] {a b : n}
    (h : (1 : Matrix n n ℂ) a b ≠ 0) : a = b := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

/-- **A read of a cell of `B` keeps the erased label.** -/
theorem moves_readB (c : HwRead X Z (Finset S × M)) (hc : InB B c) :
    Moves (fun a : (recHwSpec X Z S M).In (.inl (.inl (.inr c))) ×
        (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
      (fun a : (recHwSpec X Z S M).Out (.inl (.inl (.inr c))) ×
        (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
      ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inr c)))) id := by
  refine moves_conj (α := c.Result) _ (hwReadKraus c)
    (fun r ↦ spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r) (sum_hwReadKraus c)
    fun r q p h ↦ ?_
  obtain ⟨u', s'⟩ := q
  obtain ⟨u, s⟩ := p
  cases u; cases u'
  have hw := Qrpm.Trial.kraus_hw h
  change eraseB B (s'.1, s'.2.1) = eraseB B (s.1, s.2.1)
  cases c with
  | readH z upd =>
    simp only [hwReadKraus, readKrausH] at h
    have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨h₃, h₄⟩ := kronecker_one_ne_zero h₀
    refine Prod.ext (Prod.ext (funext fun z' ↦ ?_) (by simp only [eraseB]; rw [h₄])) hw
    simp only [eraseB]
    by_cases hz : z' ∈ B.1
    · simp [hz]
    · simp only [hz, ite_false]
      exact cellRead_apply_ne_zero h₃ z' fun e ↦ hz (e ▸ hc)
  | readK x upd =>
    obtain ⟨h₁, h₂, h₃⟩ := Qrpm.Trial.kraus_readK h
    refine Prod.ext (Prod.ext (by simp only [eraseB]; rw [h₁])
      (Prod.ext (funext fun x' ↦ ?_) (by simp only [eraseB]; rw [h₂]))) hw
    simp only [eraseB]
    by_cases hx : x' ∈ B.2.1
    · simp [hx]
    · simp only [hx, ite_false]
      exact h₃ x' fun e ↦ hx (e ▸ hc)
  | readK' x upd =>
    simp only [hwReadKraus, readKrausK'] at h
    have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨h₁, h₂⟩ := one_kronecker_ne_zero h₀
    obtain ⟨h₃, h₄⟩ := one_kronecker_ne_zero h₂
    refine Prod.ext (Prod.ext (by simp only [eraseB]; rw [h₁])
      (Prod.ext (by simp only [eraseB]; rw [h₃]) (funext fun x' ↦ ?_))) hw
    simp only [eraseB]
    by_cases hx : x' ∈ B.2.2
    · simp [hx]
    · simp only [hx, ite_false]
      exact cellRead_apply_ne_zero h₄ x' fun e ↦ hx (e ▸ hc)

/-- A record port keeps the erased label. -/
theorem moves_recordB (U : Finset S) :
    Moves (fun a : (recHwSpec X Z S M).In (.inr U) × (runtimeR (X := X) (Z := Z) m₀).D ↦
        eraseB B (dw a.2))
      (fun a : (recHwSpec X Z S M).Out (.inr U) × (runtimeR (X := X) (Z := Z) m₀).D ↦
        eraseB B (dw a.2))
      ((runtimeR (X := X) (Z := Z) m₀).step (.inr U)) id :=
  Moves.map' (moves_recStep m₀ U) (eraseB B) fun _ ↦ rfl

end ports

/-! ## Realized programs -/

section runs

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M)
  (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) {A A' C : QReg} {α β : Type}

/-- The realization of `x` at `v` moves the erased label by `g` on `runtimeR m₀`. -/
def RunsB (x : QComp (tmplSpec X Z S D M good) A A' α)
    (g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z) : Prop :=
  Moves (fun a : A × (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
    (fun a : A' × (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v x)) g

variable {g g' : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}

/-- **A move of the full label by a map commuting with the erasure moves the erased label.** -/
theorem runsB_of_runs {x : QComp (tmplSpec X Z S D M good) A A α} (h : Runs v m₀ x g)
    (hg : ∀ c, eraseB B (g c) = g' (eraseB B c)) : RunsB v m₀ B x g' :=
  Moves.map' h (eraseB B) hg

theorem runsB_pure (a : α) :
    RunsB v m₀ B (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) id :=
  runsB_of_runs v m₀ B (runs_pure v m₀ a) fun _ ↦ rfl

theorem RunsB.bind {x : QComp (tmplSpec X Z S D M good) A A' α}
    {k : α → QComp (tmplSpec X Z S D M good) A' C β} (hx : RunsB v m₀ B x g)
    (hk : ∀ a, RunsB v m₀ B (k a) g') : RunsB v m₀ B (x.bind k) (g' ∘ g) := by
  unfold RunsB
  erw [realizeT_bind₂, run₂_bind]
  exact Moves.bind hx hk

theorem movesB_relabel_frame {P Q : QReg} (e : P ≃ Q) :
    Moves (fun a : P × (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
      (fun a : Q × (runtimeR (X := X) (Z := Z) m₀).D ↦ eraseB B (dw a.2))
      ((SubInstrument.relabel e).frame (runtimeR (X := X) (Z := Z) (S := S) (M := M) m₀).D) id :=
  Moves.map' (moves_relabel_frame m₀ e) (eraseB B) fun _ ↦ rfl

/-- **A disclosure keeps the erased label as its continuation does.** -/
theorem RunsB.next {γ : Type} (f : Fetch D γ) {K : γ → QComp (tmplSpec X Z S D M good) A A β}
    (hK : RunsB v m₀ B (K (f.get v)) g) : RunsB v m₀ B (f.next K) g := by
  unfold RunsB
  rw [Qrom.Assembly.CommitRead.run_next]
  exact (movesL_queryStep m₀ (fun s ↦ eraseB B (dw s)) _ A _ (moves_recordB m₀ B f.need)).bind
    fun _ ↦ (movesB_relabel_frame m₀ B _).bind fun _ ↦ hK

/-- A local relabelling then a return keeps the erased label. -/
theorem runsB_act_relabel (e : A ≃ A') (r : β) :
    RunsB v m₀ B ((QComp.act (spec := tmplSpec X Z S D M good) (A := A) (B := A')
      (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r) id := by
  unfold RunsB
  have hp : realizeT v ((QComp.act (spec := tmplSpec X Z S D M good) (A := A) (B := A')
      (SubInstrument.relabel e)).bind fun _ ↦ QuantumComp₂.pure r) =
      (QComp.act (spec := recHwSpec X Z S M) (A := A) (B := A') (SubInstrument.relabel e)).bind
        fun _ ↦ QuantumComp₂.pure r := rfl
  rw [hp]
  erw [run₂_act_bind]
  simp only [run₂_pure]
  exact (movesB_relabel_frame m₀ B _).bind fun _ ↦ moves_pure _ r

/-- **The realized read**: one call of the lifted read port, its frame, its outcome. -/
theorem run_readCall (c : HwRead X Z M) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good (readCall c A))) =
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inr (liftRead c)))) A
        (Equiv.uniqueProd A Unit).symm).bind fun r ↦
      ((SubInstrument.relabel (Equiv.uniqueProd A Unit)).frame _).bind fun _ ↦
        SubInstrument.pure (Qrpm.Trial.unlift c r) := by
  rw [Qrpm.Trial.realize_readCall]
  erw [run₂_queryBind]
  refine congrArg _ (funext fun r ↦ ?_)
  erw [run₂_act_bind]
  simp only [run₂_pure]
  rfl

/-- **A realized read of a cell of `B` keeps the erased label.** -/
theorem runsB_read (c : HwRead X Z M) (hc : InB B c) :
    RunsB v m₀ B (readLiftQ good (readCall c A)) id := by
  unfold RunsB
  rw [run_readCall]
  exact (movesL_queryStep m₀ (fun s ↦ eraseB B (dw s)) _ A _
    (moves_readB m₀ B (liftRead c) (inB_liftRead hc))).bind fun _ ↦
      (movesB_relabel_frame m₀ B _).bind fun _ ↦ moves_pure _ _

/-- **A realized read keeps the invariant.** -/
theorem keeps3_run_read (c : HwRead X Z M) :
    Keeps3 B t ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good (readCall c A)))) := by
  rw [run_readCall]
  exact (keeps3_read m₀ B t _ _).bind fun _ ↦ (keeps3_frame _).bind fun _ ↦ keeps3_pure _

/-- **A realized read of a cell of `B` is deterministic on the invariant**: zero branch at every
outcome not holding the value of `t`. -/
theorem run_read_eq_zero (c : HwRead X Z M) (hc : InB B c) {r₀ : c.Result} (hr₀ : ¬Held t c r₀)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good (readCall c A)))).branch r₀ ρ = 0 := by
  rw [run_readCall]
  erw [DSubInstrument.branch_bind_apply]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  by_cases hr : Held t (liftRead (S := S) c) r
  · have hne : Qrpm.Trial.unlift c r ≠ r₀ := fun e ↦ hr₀ (e ▸ (held_liftRead c r).1 hr)
    have h0 := Returns.bind_all
      (x := (SubInstrument.relabel (Equiv.uniqueProd A Unit)).frame
        (runtimeR (X := X) (Z := Z) m₀).D)
      (fun _ ↦ returns_pure (Qrpm.Trial.unlift c r)) r₀ (Ne.symm hne)
    exact (LinearMap.congr_fun h0 _).trans (LinearMap.zero_apply _)
  · have hz := read_eq_zero m₀ B t (liftRead c) (inB_liftRead hc) r hr
      (Equiv.uniqueProd A Unit).symm ρ hρ
    erw [hz, map_zero]

/-- **Continuations agreeing on the held outcomes give the same branches**, on the invariant. -/
theorem bind_branch_held (c : HwRead X Z M) (hc : InB B c) {γ : Type}
    {K K' : c.Result → SubInstrument (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (C × (runtimeR (X := X) (Z := Z) m₀).D) γ}
    (hK : ∀ r, Held t c r → ∀ σ, Inv3 B t σ → ∀ y, (K r).branch y σ = (K' r).branch y σ)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (y : γ) :
    (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good (readCall c A)))).bind K).branch y ρ =
    (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good (readCall c A)))).bind K').branch y ρ := by
  refine bind_branch_congr _ ρ y fun r ↦ ?_
  by_cases hr : Held t c r
  · exact hK r hr _ (keeps3_run_read v m₀ B t c r ρ hρ) y
  · have hz := run_read_eq_zero (good := good) v m₀ B t (A := A) c hc hr ρ hρ
    erw [hz, map_zero, map_zero]

end runs

end leanSphincs.QuantumGame.Qrpm.DeployTrial
