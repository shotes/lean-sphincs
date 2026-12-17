module

public import Proof.Quantum.Multi.Account
public import Proof.Quantum.Multi.Memo
public import Proof.Quantum.Games.Direct
public import Proof.Quantum.Compat.MultiSufCma

@[expose] public section

/-!
# Grouped backward induction on the tagged source tree

The induction runs on the tagged adversary itself: a direct command is one whole layer, run as a
single state map `layer`, and is paid by one unit `c` of the verifier coefficient. A signing request
of user `u` for message `m` is evaluated by an arbitrary one-request operator `iss`, which chooses
the classical context (log, memo) of each continuation. The induction never inspects the valuation:
it is given by its one-step equations (`Unfolds`).

The residual signing capacity is a vector `cap : Q → ℕ` against charges `cost : Q → port → ℕ`; a
request decrements `cap j` by `cost j (.sign u m)` on every path, including failures and repeats.
`Q = Unit` with `signing` is the pooled cap `(q,b)`. The choice `Q = Fin n` with `atUser` tracks
individual capacities when they hold on all paths; a cap on the selected target alone does not
provide this hypothesis.

* `keyedIssue`: the memoized request over an arbitrary signing key `K` (for `n` users,
  `Keyed.Key n`): a hit runs the signer on the recorded word, a miss samples a fresh word and
  projects the prior state.
* `tagged_backward`: with `k` layers left, the value has root at most
  `ReserveBook.bound c h k cap ρ`.
* `tagged_initial`: at zero initial bank,
  `√val ≤ (verify + q c) √(rate wt) + fixed √wt`.
* `tagged_min`: two books (e.g. pooled and separate forecasts) for the **same** valuation give
  the minimum of their bounds.
-/

namespace leanSphincs.QuantumGame.Multi

open IPFunctor _root_.Quantum StaticWave.Cut
open scoped ENNReal

/-! ## The memoized request over an arbitrary key -/

section keyed

variable {K : Type} [DecidableEq K] {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- The memoized request at key `κ`: `req w` runs the signer with private word `w` and returns its
response, `G w` is the support retained before a fresh signer. Only a miss samples a word and
projects; the continuation receives the updated memo. -/
noncomputable def keyedIssue (req : Private.Word → DSubInstrument A Resp (fun _ ↦ B))
    (G : Private.Word → Set A) (κ : K) (t : Keyed.Memo K) (ρ : SubState A)
    (f : Keyed.Memo K → Resp → SubState B → ℝ≥0∞) : ℝ≥0∞ :=
  match t κ with
  | some w => ∑' r, f t r ((req w).post ρ r)
  | none => avg fun w ↦ ∑' r, f (Function.update t κ (some w)) r ((req w).post (retain (G w) ρ) r)

theorem keyedIssue_payoff (req : Private.Word → DSubInstrument A Resp (fun _ ↦ B))
    (G : Private.Word → Set A) (κ : K) (t : Keyed.Memo K)
    {f : Keyed.Memo K → Resp → SubState B → ℝ≥0∞} (hf : ∀ t' r, Payoff (f t' r)) :
    Payoff fun ρ ↦ keyedIssue req G κ t ρ f := by
  unfold keyedIssue
  cases t κ with
  | some w => exact Payoff.instrument (req w) _ fun r ↦ hf t r
  | none => exact Payoff.average fun w ↦
      (Payoff.instrument (req w) _ fun r ↦ hf _ r).restrict (G w)

end keyed

/-! ## The induction -/

variable {n : ℕ} {J : Type} {T : J → QReg} {X : QReg → Type} {D : QReg} {C H Q : Type}

/-- The source tree of a tagged adversary with leaves `X`. -/
abbrev SourceTree (n : ℕ) (T : J → QReg) (X : QReg → Type) (A : QReg) :=
  IFreeM (SignTree (taggedSpec n T)) X A

/-- The state map of one whole direct layer. -/
abbrev LayerMap (T : J → QReg) (D : QReg) :=
  ∀ {A : QReg} (b : J) (E : QReg), (A ≃ T b × E) → SubState (A × D) →
    SubState (QReg.of (T b × E) × D)

/-- A one-request operator: it chooses the context of each continuation. -/
abbrev IssueMap (n : ℕ) (D : QReg) (C : Type) :=
  ∀ {A : QReg}, Fin n → Req → (E : QReg) → (A ≃ U × E) → C → SubState (A × D) →
    (C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞) → ℝ≥0∞

/-- A local command of a tagged source tree. -/
abbrev primCmd (n : ℕ) (T : J → QReg) {A : QReg} (o : LocalSig.instruments.{0}.Op A) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .prim o

/-- A direct layer of a tagged source tree. -/
abbrev directCmd (n : ℕ) {T : J → QReg} {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .query (TaggedPort.direct b) E e

/-- A signing request of a tagged source tree. -/
abbrev signCmd (T : J → QReg) {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .query (TaggedPort.sign u m) E e

/-- The one-step equations of a valuation of tagged source trees, with classical context `C`. -/
structure Unfolds (val : ∀ {A : QReg}, SourceTree n T X A → C → SubState (A × D) → ℝ≥0∞)
    (layer : LayerMap T D) (iss : IssueMap n D C) : Prop where
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A)
    (k : (b : (primCmd n T o).Resp) → SourceTree n T X ((primCmd n T o).next b)) (c : C)
    (ρ : SubState (A × D)),
    val (.liftBind (primCmd n T o) k) c ρ =
      ∑' b, val (k (ULift.up b)) c (((LocalSig.Interp.instruments o).frame D).post ρ b)
  direct : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E)
    (k : (r : (directCmd n b E e).Resp) → SourceTree n T X ((directCmd n b E e).next r)) (c : C)
    (ρ : SubState (A × D)),
    val (.liftBind (directCmd n b E e) k) c ρ = val (k (ULift.up ())) c (layer b E e ρ)
  sign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : (r : (signCmd T u m E e).Resp) → SourceTree n T X ((signCmd T u m E e).next r)) (c : C)
    (ρ : SubState (A × D)),
    val (.liftBind (signCmd T u m E e) k) c ρ =
      iss u m E e c ρ fun c' r τ ↦ val (k (ULift.up r)) c' τ
  payoff : ∀ {A : QReg} (x : SourceTree n T X A) (c : C), Payoff (val x c)

/-- The capacities after a command. -/
def ReserveBook.after (cost : Q → TaggedPort n J → ℕ) (cap : Q → ℕ) (i : TaggedPort n J) : Q → ℕ :=
  fun j ↦ cap j - cost j i

section induction

variable (val : ∀ {A : QReg}, SourceTree n T X A → C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap T D) (iss : IssueMap n D C) (book : ReserveBook D C H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n J → ℕ)

/-- The compositional laws of the grouped induction: terminal, local, layer and one-request. -/
structure GroupedRules : Prop where
  leaf : ∀ {A : QReg} (x : X A) h (cl : C) cap (ρ : SubState (A × D)), book.valid h cl cap ρ →
    val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c h 0 cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h (cl : C) cap (ρ : SubState (A × D)),
    book.valid h cl cap ρ → let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h cl cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h cap (d.post ρ b)) ≤ book.bank h cap ρ
  layer : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) h (cl : C) cap
    (ρ : SubState (A × D)), book.valid h cl cap ρ → let σ := layer b E e ρ
    book.valid h cl cap σ ∧ wt σ ≤ wt ρ ∧
      book.bank h cap σ ^ (2⁻¹ : ℝ) ≤ book.bank h cap ρ ^ (2⁻¹ : ℝ) +
        c * (book.rate h cap * wt ρ) ^ (2⁻¹ : ℝ)
  request : ∀ (k : ℕ) {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) h (cl : C) cap
    (ρ : SubState (A × D)), (∀ j, cost j (.sign u m) ≤ cap j) → book.valid h cl cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r, Payoff (f c' r)) →
      (∀ c' r h' τ, book.valid h' c' (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r τ ^ (2⁻¹ : ℝ) ≤ book.bound c h' k (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c h k cap ρ

variable {val layer iss book c cost}

/-- **Grouped backward induction.** With `k` layers and residual capacities `cap` left, the root of
the value is at most `√bank + (verify + k c) √(rate wt) + fixed √wt`. -/
theorem tagged_backward (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss book c cost)
    (hcost : ∀ j b, cost j (.direct b) = 0) {A : QReg} (x : SourceTree n T X A) {k : ℕ}
    {cap : Q → ℕ} (hk : x.IsChargeBound (charge direct) k)
    (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (h : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid h cl cap ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c h k cap ρ := by
  induction x using IFreeM.inductionOn generalizing k cap h cl with
  | pure A x =>
    exact (rules.leaf x h cl cap ρ hi).trans (book.bound_mono_layers c h (Nat.zero_le k) cap ρ)
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hk
    have hs' := fun j ↦ (IFreeM.isChargeBound_liftBind_iff _ _ _).1 (hs j)
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,contract⟩ := rules.prim o h cl cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.prim o k' cl ρ)).trans_le ?_
      refine book.local_step (Y := LocalSig.instruments.next o) c
        ((LocalSig.Interp.instruments o).frame D) contract fun b ↦ ?_
      exact ih (ULift.up b) (hk.2 _) (fun j ↦ ((hs' j).2 _).mono (Nat.sub_le _ _)) h cl _
        (keep b)
    cases i with
    | direct b =>
      have hk1 : 1 ≤ k := hk.1
      obtain ⟨keep,hm,grow⟩ := rules.layer b E e h cl cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.direct b E e k' cl ρ)).trans_le ?_
      refine (ih (ULift.up ()) (hk.2 _) (fun j ↦ ?_) h cl _ keep).trans
        (book.layer_step c hk1 h cap hm grow)
      have := (hs' j).2 (ULift.up ())
      change IFreeM.IsChargeBound _ _ (cap j - cost j (.direct b)) at this
      rwa [hcost, Nat.sub_zero] at this
    | sign u m =>
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.sign u m E e k' cl ρ)).trans_le ?_
      refine rules.request k u m E e h cl cap ρ (fun j ↦ (hs' j).1) hi _
        (fun c' r ↦ hv.payoff _ c') fun c' r h' τ hτ ↦ ?_
      exact ih (ULift.up r) ((hk.2 _).mono (Nat.sub_le _ _)) (fun j ↦ (hs' j).2 _) h' c' τ hτ

/-- **The initial reserve.** At zero initial bank only the coefficient and the fixed terminal
amplitude remain. -/
theorem tagged_initial (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss book c cost)
    (hcost : ∀ j b, cost j (.direct b) = 0) {A : QReg} (x : SourceTree n T X A) {q : ℕ}
    {cap : Q → ℕ} (hk : x.IsChargeBound (charge direct) q)
    (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (h : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid h cl cap ρ)
    (h0 : book.bank h cap ρ = 0) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤
      (book.verify + q * c) * (book.rate h cap * wt ρ) ^ (2⁻¹ : ℝ) +
        book.fixed * wt ρ ^ (2⁻¹ : ℝ) :=
  (tagged_backward hv rules hcost x hk hs h cl ρ hi).trans_eq (book.bound_zero_bank c q h0)

/-- **Two analyses of the same process.** The minimum of the two reserves bounds the value; this is
not a state-dependent choice between the books. -/
theorem tagged_min {Q' H' : Type} {book' : ReserveBook D C H' Q'} {c' : ℝ≥0∞}
    {cost' : Q' → TaggedPort n J → ℕ} (hv : Unfolds val layer iss)
    (rules : GroupedRules val layer iss book c cost)
    (rules' : GroupedRules val layer iss book' c' cost')
    (hcost : ∀ j b, cost j (.direct b) = 0) (hcost' : ∀ j b, cost' j (.direct b) = 0)
    {A : QReg} (x : SourceTree n T X A) {k : ℕ} {cap : Q → ℕ} {cap' : Q' → ℕ}
    (hk : x.IsChargeBound (charge direct) k)
    (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (hs' : ∀ j, x.IsChargeBound (charge (cost' j)) (cap' j))
    (h : H) (g : H') (cl : C) (ρ : SubState (A × D)) (hi : book.valid h cl cap ρ)
    (hi' : book'.valid g cl cap' ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ min (book.bound c h k cap ρ) (book'.bound c' g k cap' ρ) :=
  le_min (tagged_backward hv rules hcost x hk hs h cl ρ hi)
    (tagged_backward hv rules' hcost' x hk hs' g cl ρ hi')

end induction

/-! ## The two residual capacities -/

/-- The pooled capacity `b`: every request decrements the total. -/
def pooledCost : Unit → TaggedPort n J → ℕ := fun _ ↦ signing

/-- The separate capacities `k`: a request of `u` decrements `k u` only. -/
def separateCost : Fin n → TaggedPort n J → ℕ := atUser

theorem pooledCost_direct (j : Unit) (b : J) : pooledCost (n := n) j (.direct b) = 0 := rfl

theorem separateCost_direct (j : Fin n) (b : J) : separateCost j (.direct b) = 0 := rfl

theorem pooled_after (cap : Unit → ℕ) (u : Fin n) (m : Req) :
    ReserveBook.after (pooledCost (J := J)) cap (.sign u m) = fun j ↦ cap j - 1 := rfl

theorem separate_after [DecidableEq (Fin n)] (cap : Fin n → ℕ) (u : Fin n) (m : Req) :
    ReserveBook.after (separateCost (J := J)) cap (.sign u m) =
      Function.update cap u (cap u - 1) := by
  funext v
  by_cases hv : v = u
  · subst hv; simp [ReserveBook.after, separateCost, atUser]
  · simp [ReserveBook.after, separateCost, atUser, hv, Ne.symm hv]

variable {P : ℕ} {I : Type} {R : I → QReg}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}
  {c : ℝ≥0∞}

/-- **Pooled cap `(q,b)`.** A bounded adversary at its total cap `B`. -/
theorem tagged_pooled (hv : Unfolds val layer iss)
    {pool : ReserveBook D C H Unit} (rules : GroupedRules val layer iss pool c pooledCost)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (h : H) (cl : C)
    (ρ : SubState (U × D)) (hi : pool.valid h cl (fun _ ↦ B) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ pool.bound c h q (fun _ ↦ B) ρ :=
  tagged_backward hv rules pooledCost_direct (a pk) (ha pk).1 (fun _ ↦ (ha pk).2.1) h cl ρ hi

end leanSphincs.QuantumGame.Multi
