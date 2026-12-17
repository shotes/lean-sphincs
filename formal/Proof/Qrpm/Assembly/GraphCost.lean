module

public import Proof.Qrpm.Assembly.GraphRuntime
public import Proof.Qrpm.Assembly.GraphCostVerify

@[expose] public section

/-!
# The calls of runtime 1's graph-signer game on every path

`GraphRuntime.graphGame p P T R π y b` makes, along **every** path (every measurement outcome,
every read result, aborting branches and failed requests included):

* `graphGame_sponge`: at most `6 q` calls of the sponge ports `h`, `k`, `k'`, for an adversary
  with `q` calls of `π` and `π⁻¹` (`simCompiler`, six calls per call); the honest parts make none;
* `graphGame_read`: at most `3 (s (limit p + numLayers 2^19) + 920)` read-port calls for `s`
  signing requests: every request runs the graph signer, at most `limit p + numLayers 2^19`
  permutation calls on every path (`GraphSigner.within_request`), and the verifier at most `920`
  on every path for any bytes (`within_verifyProg`), each permutation call three reads
  (`permRead`);
* `graphGame_total`: at `s = p.limit`, at most `6 q + graphReads p` calls in all, with
  `graphReads p + 38 ≤ 2^48` (`graphReads_add_le`), the budget `K` of
  `EligibleWindow.prior_window_struct`.

The game-level statements are instances of `isChargeBound_gameOf`: any key program, any request
programs and any verifier programs over runtime 1's ports, with a direct budget of the adversary
charged per sponge port and a per-request charge of the request programs.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphCost

open Spec Model Private Stopped StaticWave Core GraphRuntime Paths QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge
  IPFunctor

/-! ### Charges -/

/-- Two budgets add along every path. -/
theorem isChargeBound_add {I : Type*} {P : IPFunctor.Endo I} {X : I → Type*} {s : I}
    {x : IFreeM P X s} {c₁ c₂ : (s : I) → P.A s → ℕ} {n₁ n₂ : ℕ}
    (h₁ : x.IsChargeBound c₁ n₁) (h₂ : x.IsChargeBound c₂ n₂) :
    x.IsChargeBound (fun s a ↦ c₁ s a + c₂ s a) (n₁ + n₂) := by
  induction x using IFreeM.inductionOn generalizing n₁ n₂ with
  | pure => trivial
  | liftBind s a k ih =>
    rw [IFreeM.isChargeBound_liftBind_iff] at h₁ h₂ ⊢
    exact ⟨by omega, fun y ↦ (ih y (h₁.2 y) (h₂.2 y)).mono (by omega)⟩

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

theorem isChargeBound_map {B C : QReg} {α β : Type} {κ : (hwReadSpec X Z M).Port → ℕ} {n : ℕ}
    {x : QComp (hwReadSpec X Z M) B C α} (f : α → β)
    (h : IFreeM.IsChargeBound x (portCharge κ) n) :
    IFreeM.IsChargeBound (x.map f) (portCharge κ) n := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact (FreeM₂.isChargeBound_bind h fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono
    (Nat.add_zero n).le

variable [AddCommGroup X] [AddCommGroup Z]

/-- **One permutation call is three read-port calls.** -/
theorem isChargeBound_permRead (κ : (hwReadSpec X Z M).Port → ℕ) {n : ℕ}
    (hκ : ∀ c, κ (.inr c) ≤ n) (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z) :
    IFreeM.IsChargeBound (permRead π B s) (portCharge κ) (3 * n) := by
  unfold permRead
  refine (FreeM₂.isChargeBound_bind ((isChargeBound_readCall κ _ B).mono (hκ _)) fun _ ↦
    FreeM₂.isChargeBound_bind ((isChargeBound_readCall κ _ B).mono (hκ _)) fun _ ↦
      isChargeBound_map _ ((isChargeBound_readCall κ _ B).mono (hκ _))).mono (by omega)

end ports

/-! ### The translated adversary and the game over runtime 1's ports -/

section game

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

theorem charge_eq_portCharge (cost : QuantumGame.Port SpongePort → ℕ) :
    (charge (R := spongeIn X Z) cost) = portCharge cost := by
  funext A c
  cases c <;> rfl

/-- A signing request is charged as its request program. -/
theorem isChargeBound_signCallQ (κ : (hwReadSpec X Z M).Port → ℕ)
    (sgn : Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp) (m : Req) (E : QReg) {A : QReg}
    (ℓ : A ≃ (spec (spongeIn X Z)).In (.sign m) × E) {n : ℕ}
    (h : IFreeM.IsChargeBound (sgn m A) (portCharge κ) n) :
    IFreeM.IsChargeBound (signCallQ sgn m E ℓ) (portCharge κ) n := by
  unfold signCallQ
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) h fun r ↦ ?_).mono (Nat.add_zero n).le
  exact (IFreeM.isChargeBound_liftBind_iff
    (P := QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))
    (c := portCharge κ) _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩

/-- **The translated adversary**: a direct call of port `i` is the sponge port `i`, charged at
most as the game charges it, and a signing request for `m` is a request program, charged at most
`cost (.sign m)`. -/
theorem isChargeBound_readSigns (κ : (hwReadSpec X Z M).Port → ℕ)
    (cost : QuantumGame.Port SpongePort → ℕ) (hd : ∀ i, κ (.inl i) ≤ cost (.direct i))
    (sgn : Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    (hs : ∀ m B, IFreeM.IsChargeBound (sgn m B) (portCharge κ) (cost (.sign m)))
    {α : Type} {A B : QReg} (x : QComp (spec (spongeIn X Z)) A B α) {n : ℕ}
    (hx : IFreeM.IsChargeBound x (charge cost) n) :
    IFreeM.IsChargeBound (readSigns sgn x) (portCharge κ) n := by
  rw [charge_eq_portCharge] at hx
  induction x using QuantumComp₂.inductionOn generalizing n with
  | pure A a => trivial
  | primBind A B o k ih =>
    replace hx := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hx
    change IFreeM.IsChargeBound (QuantumComp₂.primBind o fun b ↦ readSigns sgn (k b)) _ n
    exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun b ↦ ih b (hx b)
  | queryBind A B i E ℓ k ih =>
    replace hx := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hx
    cases i with
    | direct i =>
      change IFreeM.IsChargeBound
        (QuantumComp₂.queryBind (L := LocalSig.instruments) (spec := hwReadSpec X Z M) (.inl i) E ℓ
          fun b ↦ readSigns sgn (k b)) _ n
      refine (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).2
        ⟨(hd i).trans hx.1, fun r ↦ (ih r (hx.2 r)).mono ?_⟩
      have := hd i
      omega
    | sign m =>
      change IFreeM.IsChargeBound
        (QuantumComp₂.bind (signCallQ sgn m E ℓ) fun r ↦ readSigns sgn (k r)) _ n
      exact (FreeM₂.isChargeBound_bind (isChargeBound_signCallQ κ sgn m E ℓ (hs m A))
        fun r ↦ ih r (hx.2 r)).mono (by have := hx.1; omega)

/-- **The game over runtime 1's ports**: the key program, the translated adversary and the
verifier, along every path. -/
theorem isChargeBound_gameOf (κ : (hwReadSpec X Z M).Port → ℕ)
    (cost : QuantumGame.Port SpongePort → ℕ) (hd : ∀ i, κ (.inl i) ≤ cost (.direct i))
    {κt : Type} (kq : QComp (hwReadSpec X Z M) U U κt) (pkOf : κt → PK)
    (sgn : κt → Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    (vq : κt → F → QComp (hwReadSpec X Z M) U U Bool) (b : Adversary (spongeIn X Z))
    {nk n nv : ℕ} (hk : IFreeM.IsChargeBound kq (portCharge κ) nk)
    (hs : ∀ k m B, IFreeM.IsChargeBound (sgn k m B) (portCharge κ) (cost (.sign m)))
    (hv : ∀ k f, IFreeM.IsChargeBound (vq k f) (portCharge κ) nv)
    (hb : ∀ pk, IFreeM.IsChargeBound (b pk) (charge cost) n) :
    IFreeM.IsChargeBound (gameOf kq pkOf sgn vq b) (portCharge κ) (nk + (n + nv)) := by
  unfold gameOf
  exact FreeM₂.isChargeBound_bind hk fun k ↦ FreeM₂.isChargeBound_bind
    (isChargeBound_readSigns κ cost hd (sgn k) (hs k) _
      (by unfold logged; exact charge_logSigns _ [] (hb (pkOf k))))
    fun o ↦ isChargeBound_map (fun v ↦ (o, v)) (hv k o.1)

end game

/-! ### The graph signer's game -/

/-- The read-port calls of the honest parts at the signing limit: `3` per permutation call of
`p.limit` requests of the graph signer and of the verifier. -/
def graphReads (p : Profile) : ℕ :=
  3 * (p.limit * (limit p + @numLayers p.params * 2 ^ 19) + 920)

/-- The budget of `EligibleWindow.prior_window_struct`. -/
theorem graphReads_add_le (p : Profile) : graphReads p + 38 ≤ 2 ^ 48 := by
  cases p <;> decide

variable {A : Type} [Fintype A] [DecidableEq A] (p : Profile) (P : Word) (T : Table) (R : Bases)
  (π : Equiv.Perm (X × Z)) (y : @Round p.params → X)

theorem isChargeBound_blockRead (κ : (hwReadSpec X Z A).Port → ℕ) {n : ℕ}
    (hκ : ∀ c, κ (.inr c) ≤ n) (B : QReg) (x : GraphSigner.Input) :
    IFreeM.IsChargeBound (blockRead (A := A) π B x) (portCharge κ) (3 * n) :=
  isChargeBound_map _ (isChargeBound_map _ (isChargeBound_permRead κ hκ π B _))

theorem isChargeBound_keccakRead (κ : (hwReadSpec X Z A).Port → ℕ) {n : ℕ}
    (hκ : ∀ c, κ (.inr c) ≤ n) (B : QReg) (s : KeccakState) :
    IFreeM.IsChargeBound (keccakRead (M := A) π B s) (portCharge κ) (3 * n) :=
  isChargeBound_map _ (isChargeBound_permRead κ hκ π B _)

/-- The game of the graph signer with a direct budget `q` per sponge port and a budget `c` per
request (`n` per honest permutation call). -/
theorem isChargeBound_graphGame (κ : (hwReadSpec X Z A).Port → ℕ)
    (cost : QuantumGame.Port SpongePort → ℕ) (hd : ∀ i, κ (.inl i) ≤ cost (.direct i))
    {n : ℕ} (hκ : ∀ c, κ (.inr c) ≤ n)
    (hc : ∀ m, 3 * n * (limit p + @numLayers p.params * 2 ^ 19) ≤ cost (.sign m))
    (b : Adversary Ports) {N : ℕ}
    (hb : ∀ pk, IFreeM.IsChargeBound ((simCompiler π).compile b pk) (charge cost) N) :
    IFreeM.IsChargeBound (graphGame (A := A) p P T R π y b) (portCharge κ)
      (N + 3 * n * 920) := by
  let _ : Params := p.params
  refine (isChargeBound_gameOf κ cost hd _ _ _ _ _ (nk := 0) (IFreeM.isChargeBound_pure _ _)
    (fun _ m B ↦ (isChargeBound_compile _ κ (isChargeBound_blockRead π κ hκ B) _ _
      (GraphSigner.within_request p P T R _ m)).mono (hc m))
    (fun _ f ↦ isChargeBound_compile _ κ (isChargeBound_keccakRead π κ hκ U) _ _
      (within_verifyProg P T _ f)) hb).mono (by omega)

variable {b : Adversary Ports} {q s : ℕ}

/-- **At most `6 q` sponge calls** on every path. -/
theorem graphGame_sponge (hb : Bounded b q s) :
    IFreeM.IsChargeBound (graphGame (A := A) p P T R π y b)
      (portCharge fun i : (hwReadSpec X Z A).Port ↦ if hwCls (.inl i) then 0 else 1) (6 * q) :=
  (isChargeBound_graphGame p P T R π y _ direct (fun i ↦ by simp [hwCls, direct])
    (n := 0) (fun c ↦ by simp [hwCls]) (fun m ↦ by simp) b
    (fun pk ↦ ((bounded_simulate π hb) pk).1)).mono (by omega)

/-- **At most `3 (s (limit p + numLayers 2^19) + 920)` read-port calls** on every path. -/
theorem graphGame_read (hb : Bounded b q s) :
    IFreeM.IsChargeBound (graphGame (A := A) p P T R π y b)
      (portCharge fun i : (hwReadSpec X Z A).Port ↦ if hwCls (.inl i) then 1 else 0)
      (3 * (s * (limit p + @numLayers p.params * 2 ^ 19) + 920)) := by
  set c := 3 * (limit p + @numLayers p.params * 2 ^ 19)
  have hm : (fun A cmd ↦ c * charge (R := spongeIn X Z) signing A cmd) =
      charge fun i ↦ c * signing i := by
    funext A cmd
    cases cmd with
    | prim => rfl
    | query i => rfl
  refine (isChargeBound_graphGame p P T R π y _ (fun i ↦ c * signing i)
    (fun i ↦ by simp [hwCls, signing]) (n := 1) (fun c ↦ by simp [hwCls])
    (fun m ↦ by simp [c, signing]) b (N := c * s) fun pk ↦ ?_).mono ?_
  · rw [← hm]
    exact ((bounded_simulate π hb) pk).2.mul c
  · exact le_of_eq (by simp only [c]; ring)

/-- **At most `6 q + graphReads p` calls in all** at the signing limit, with
`graphReads p + 38 ≤ 2^48`. -/
theorem graphGame_total (hb : Bounded b q p.limit) :
    IFreeM.IsChargeBound (graphGame (A := A) p P T R π y b)
      (portCharge fun _ : (hwReadSpec X Z A).Port ↦ 1) (6 * q + graphReads p) := by
  have h := isChargeBound_add (graphGame_sponge p P T R π y (A := A) hb)
    (graphGame_read p P T R π y (A := A) hb)
  have e : (fun B c ↦ portCharge (fun i : (hwReadSpec X Z A).Port ↦
      if hwCls (.inl i) then 0 else 1) B c + portCharge (fun i : (hwReadSpec X Z A).Port ↦
        if hwCls (.inl i) then 1 else 0) B c) =
      portCharge (L := LocalSig.instruments.{0}) fun _ : (hwReadSpec X Z A).Port ↦ 1 := by
    funext B c
    cases c with
    | prim => rfl
    | query i => cases h : hwCls (.inl i) <;> simp [portCharge, h]
  rw [← e]
  exact h

end leanSphincs.QuantumGame.Qrpm.GraphCost
