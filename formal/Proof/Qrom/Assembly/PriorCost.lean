module
public import Proof.Qrom.Assembly.Ready
public import Proof.Qrom.Assembly.PriorGrade

@[expose] public section

/-!
# The prior charge of installing and publishing

The prior grade (`PriorGrade.priorGrade nonDigest`) charges a program port of cell `z` only when `z`
is the address of a `120`-byte input. A realized fetch continues only with the actual reply, and an
honest table input there has `42 + 20 k ≤ 842` bytes, never `120`; so the realized installation of
a batch costs nothing (`install_prior_cost`), and a signing request costs at most one per trial of
the staged signer (`publish_prior_cost`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged
open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open leanSphincs.Quantum.Truncation (scanCutoff)

section fetch

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type}
  {B : QReg} {α β : Type} {good : LazyProg X Z S D → Prop}

/-- A realized fetch continues only with the actual reply `f.get v`. -/
theorem fetch_cost_get (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ) (f : Fetch D α)
    {k : α → Stage X Z D M good B β} {n : ℕ} (hz : κ (.inr f.need) = 0)
    (hk : IFreeM.IsChargeBound (realizeT v (k (f.get v))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (f.next k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨?_, fun _ ↦ ?_⟩
  · exact hz.le.trans (Nat.zero_le _)
  · change IFreeM.IsChargeBound _ _ (n - κ (.inr f.need))
    rw [hz, Nat.sub_zero]
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk⟩

end fetch

/-- A cell off `120`-byte inputs is free. -/
theorem cellCost_nonDigest {z : Address} (h : z.1 ≠ 120) :
    PriorGrade.cellCost PriorGrade.nonDigest z = 0 := by
  simp [PriorGrade.cellCost, PriorGrade.nonDigest, h]

/-- An input of `42 + 20 k ≤ 842` bytes is not a `120`-byte input. -/
theorem length_ne_digest {x : List UInt8} {k : ℕ} (hl : x.length = 42 + 20 * k)
    (hle : x.length ≤ 842) : (x.length : ZMod 843) ≠ 120 := fun h ↦ by
  have h₁ : (120 : ZMod 843).val = 120 := ZMod.val_ofNat_of_lt (by norm_num)
  have h₂ := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hl, h₁] at h₂
  omega

variable (p : Profile) (P : Word)

/-- An honest cell of the private game's table is not the address of a `120`-byte input. -/
theorem Tg_cell_ne_digest (T : Table) (s : @Graph.Act p.params)
    (v : @Graph.Act p.params → DigestResponse) : ((Graph.Tg p P T).cell s v).1 ≠ 120 := by
  let _ := p.params
  obtain ⟨k, -, hl⟩ := Graph.length_input (Graph.parT (Graph.shakeOf P T) (decSeed zeros))
    (Graph.otsT (Graph.shakeOf P T) (decSeed zeros)) (Graph.ftsT (Graph.shakeOf P T) (decSeed zeros))
    (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) s v
  exact length_ne_digest hl (Graph.length_input_le _ _ _ _ s v)

/-- A program port costs its charge. -/
theorem put_cost (B : QReg) (w : @World p.params)
    (κ : (recHwSpec DigestResponse Address (@Coord p.params) (@Selector.Memory p.params)).Port → ℕ)
    (z : Address) (y : DigestResponse) (h : κ (.inl (.inr (.programH z y))) = 0) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (put B z y)) (portCharge κ) 0 :=
  (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.le, fun _ ↦
    (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦
      IFreeM.isChargeBound_pure _ _⟩⟩

/-- Emitting a retained position programs its honest cell, which is free. -/
theorem emit_prior_cost (B : QReg) (w : @World p.params) (s : @Graph.Act p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (emit B (par p P (tab w)) (reader p P (tab w)) s))
      (portCharge (PriorGrade.priorCost PriorGrade.nonDigest)) 0 := by
  let _ := p.params
  have hx : (address (((reader p P (tab w)).payload (par p P (tab w)) s.val).get w)).1 ≠ 120 := by
    have he := payload_eq p P (tab w) (rows w) s
    rw [assign_rows_tab] at he
    rw [he]
    exact Tg_cell_ne_digest p P (tab w) s (rows w)
  refine fetch_cost_get w _ _ rfl ?_
  exact Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ put_cost p B w _ _ _ (cellCost_nonDigest hx)

/-- **Installing a batch is free** for the prior charge. -/
theorem install_prior_cost (B : QReg) (w : @World p.params) (g : @Batch p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (install p P (tab w) B g))
      (portCharge (PriorGrade.priorCost PriorGrade.nonDigest)) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_prior_cost p P B w s

/-- **A signing request** costs at most one prior charge per trial of the staged signer. -/
theorem publish_prior_cost (R : Bases) (w : @World p.params) (m : Req) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (publishSign p P (tab w) R m B))
      (portCharge (PriorGrade.priorCost PriorGrade.nonDigest))
      (Stopped.limit p + numLayers * 2 ^ 19) := by
  have hl : scanCutoff p = Stopped.limit p := by cases p <;> rfl
  let _ := p.params
  have hr : ∀ c, PriorGrade.priorCost (X := DigestResponse) (Z := Address)
      (S := @Coordinates.Coord p.params) (M := @Selector.Memory p.params) PriorGrade.nonDigest
      (.inl (.inl (.inr c))) ≤ 1 := by
    intro c
    cases c with
    | readH z _ => exact PriorGrade.cellCost_le_one _ z
    | readK => exact Nat.zero_le _
    | readK' => exact Nat.zero_le _
  refine (publishing_cost _ _ _ _ _ _ _ _ (fun _ ↦ rfl)
    (fun x ↦ ask_charge p _ hr w (par p P (tab w)) B x)
    (fun _ _ ↦ install_prior_cost p P B w _)).mono ?_
  rw [Nat.one_mul, hl]

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
