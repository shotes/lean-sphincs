module

public import Proof.Qrpm.Assembly.GraphCost
public import Proof.Qrpm.Assembly.Install
public import Proof.Qrpm.Assembly.RecordGame
public import Proof.Qrpm.Assembly.StagedGame
public import Proof.Qrpm.Assembly.JointPath

@[expose] public section

/-!
# The calls of the realized staged pieces on every path

Realized at any hidden values `v`, along **every** path:

* `install_charge`: `Staged.install` costs nothing in any ledger charging the record ports and
  the program ports `0` (its reveals and its hardwiring are all it does);
* `ask_charge`: a staged permutation query `Staged.ask` costs at most `3 r` when every read port
  costs at most `r` (its three tagged reads);
* `tag_verify_charge`: the tagged verifier `tag π U (uv g) (verifyProg P T pk g)` costs at most
  `3 r * 920` (`within_verifyProg`, three reads per permutation call).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open IPFunctor Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open GraphCost (isChargeBound_map)

/-! ### Tagged reads -/

section tagged

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **A tagged permutation call is three read-port calls.** -/
theorem taggedPerm_charge (π : Equiv.Perm (X × Z)) (κ : (hwReadSpec X Z M).Port → ℕ) {n : ℕ}
    (hκ : ∀ c, κ (.inr c) ≤ n) (B : QReg) (s : X × Z) (u : X × Z → M → Option X → M) :
    IFreeM.IsChargeBound (taggedPerm π B s u) (portCharge κ) (3 * n) := by
  unfold taggedPerm
  refine (FreeM₂.isChargeBound_bind ((isChargeBound_readCall κ _ B).mono (hκ _)) fun _ ↦
    FreeM₂.isChargeBound_bind ((isChargeBound_readCall κ _ B).mono (hκ _)) fun _ ↦
      isChargeBound_map _ ((isChargeBound_readCall κ _ B).mono (hκ _))).mono (by omega)

variable {S : Type} [DecidableEq S] {D : S → Type} (v : (s : S) → D s)
  (κ : (recHwSpec X Z S M).Port → ℕ) {r : ℕ} (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r)
  (π : Equiv.Perm (X × Z))

include hr

theorem readCharge_le (c : HwRead X Z M) : readCharge κ (.inr c) ≤ r :=
  hr _

/-- **A staged query is three reads.** -/
theorem ask_charge (u : Mark M) (B : QReg) (x : Input) :
    IFreeM.IsChargeBound (realizeT v (ask (D := D) π u B x)) (portCharge κ) (3 * r) :=
  charge_readLift v κ (isChargeBound_map _ (isChargeBound_map _
    (taggedPerm_charge π _ (readCharge_le κ hr) B _ (u x))))

/-- **A tagged classical program**: three reads per permutation call. -/
theorem tag_charge {good : LazyProg X Z S D → Prop} {α : Type} (B : QReg)
    (u : Model.KeccakState → X × Z → M → Option X → M) (q : PermProg α) {d : ℕ}
    (hq : Within q d) :
    IFreeM.IsChargeBound (realizeT v (tag (good := good) π B u q)) (portCharge κ) (3 * r * d) :=
  charge_readLift v κ (isChargeBound_compile _ _
    (fun x ↦ isChargeBound_map _ (taggedPerm_charge π _ (readCharge_le κ hr) B _ (u x))) q d hq)

/-- **The tagged verifier makes at most `3 r * 920` read-port calls** on every path, for every
key and every forgery. -/
theorem tag_verify_charge {good : LazyProg X Z S D → Prop} (uv : F → GraphKey.Mark M)
    (P : Word) (T : Table) (pk : Bytes) (g : F) :
    IFreeM.IsChargeBound (realizeT v (tag (good := good) π U (uv g) (verifyProg P T pk g)))
      (portCharge κ) (3 * r * 920) :=
  tag_charge v κ hr π U (uv g) _ (GraphCost.within_verifyProg P T pk g)

end tagged

/-! ### Reveals and hardwiring -/

section free

variable {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ)
  {B C : QReg} {α : Type} {n : ℕ}

/-- A reveal costs its record port. -/
theorem revealThen_charge (hz : ∀ T, κ (.inr T) = 0) (T : Finset S)
    {k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B C α}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (revealThen good T k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨(hz _).le.trans (Nat.zero_le _), fun b ↦ ?_⟩
  change IFreeM.IsChargeBound _ _ (n - κ (.inr T))
  rw [hz, Nat.sub_zero]
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk _⟩

/-- A template program port costs the program port it realizes. -/
theorem progThen_charge (hp : ∀ w, κ (.inl (.inr w)) = 0) (q : LazyProg X Z S D) (hq : good q)
    {k : QComp (tmplSpec X Z S D M good) B C α}
    (hk : IFreeM.IsChargeBound (realizeT v k) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (progThen q hq k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨(hp _).le.trans (Nat.zero_le _), fun _ ↦ ?_⟩
  change IFreeM.IsChargeBound _ _ (n - κ (.inl (.inr (q.realize v))))
  rw [hp, Nat.sub_zero]
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk⟩

end free

/-! ### The joint paths -/

section joint

open scoped Classical

variable [Params] {M : Type} [Fintype M] [DecidableEq M] {A B : QReg} {α : Type}
  (v : (s : Joint.Coord) → GraphSigner.Field Val s)
  (κ : (recHwSpec X Z Joint.Coord M).Port → ℕ) (hz : ∀ T, κ (.inr T) = 0)
  (hp : ∀ w, κ (.inl (.inr w)) = 0) (π : Equiv.Perm (X × Z)) {n : ℕ}

include hz in
theorem peek_charge (i : Paths.Slot) {k : Val i → QComp (Joint.Circuit M) A B α}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (Joint.peek i k)) (portCharge κ) n :=
  revealThen_charge v κ hz _ fun _ ↦ hk _

include hz hp in
theorem openRound_charge (r : Round) (s : X × Z) {k : X × Z → QComp (Joint.Circuit M) A B α}
    (hk : ∀ w, IFreeM.IsChargeBound (realizeT v (k w)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (Joint.openRound π r s k)) (portCharge κ) n :=
  peek_charge v κ hz _ fun _ ↦ peek_charge v κ hz _ fun _ ↦ peek_charge v κ hz _ fun _ ↦
    progThen_charge v κ hp _ _ (progThen_charge v κ hp _ _ (progThen_charge v κ hp _ _ (hk _)))

include hz hp in
theorem openThrough_charge (s : Position) (bs : List X) (j : ℕ) (hj : j < nBlk s)
    (k : X × Z → QComp (Joint.Circuit M) A B α)
    (hk : ∀ w, IFreeM.IsChargeBound (realizeT v (k w)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (Joint.openThrough π s bs j hj k)) (portCharge κ) n := by
  induction j generalizing k with
  | zero => exact openRound_charge v κ hz hp π _ _ hk
  | succ j ih =>
    rw [Joint.openThrough]
    exact ih _ _ fun _ ↦ openRound_charge v κ hz hp π _ _ hk

end joint

/-! ### Installation -/

open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (B : QReg) (v : (s : @Joint.Coord p.params) → @Values p.params s)
  (κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ) (hz : ∀ T, κ (.inr T) = 0)
  (hp : ∀ w, κ (.inl (.inr w)) = 0)

include hz hp

theorem emit_charge (s : @Position p.params) :
    IFreeM.IsChargeBound (realizeT v (emit (M := M) π p P T B s)) (portCharge κ) 0 := by
  let _ := p.params
  exact Fetch.cost v κ hz _ fun _ ↦
    openThrough_charge v κ hz hp π _ _ _ _ _ fun _ ↦ IFreeM.isChargeBound_pure _ _

/-- **Installation is free** on every path, in any ledger charging the record ports and the
program ports `0`. -/
theorem install_charge (g : @Batch p.params) :
    IFreeM.IsChargeBound (realizeT v (install (M := M) π p P T B g)) (portCharge κ) 0 := by
  let _ := p.params
  exact batch_zero κ fun s _ ↦ emit_charge π p P T B v κ hz hp s

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
