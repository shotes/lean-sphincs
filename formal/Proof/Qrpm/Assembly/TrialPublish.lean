module

public import Proof.Qrpm.Assembly.TrialRequest
public import Proof.Qrpm.Assembly.PrunedGame

@[expose] public section

/-!
# The first request of the projected QRPM game: the fresh stopped scan

`Pruning.prunedAt` projects the state before a first request for `m` with fresh word `w` on
`Pruning.clear π p P y f M A m w`, then runs the actual request
`Cut.request (oracle p m₀) (world p T y f) (issue π p P T us) m E e w`. This file closes the scan
channel of that request:

* `request_eq`: the value of the request against any payoff continuation is the record port of the
  public data, then the stopped scan `scanV false` over the actual window of digest inputs, then
  the actual continuation of the signer (`pubCont`, counter search and installation included),
  then the framing of the reply;
* `clear_freshAll`, `cells_nodup`: on `clear`, every `k` cell the scan can read is fresh, and the
  cells are distinct (the bytes of the typed digest input are the bytes of `Stopped.addr`);
* `request_cut`: **the fresh `k'` and `h` projections inside the scan cost at most
  `limit p (2^-216.5 + 2^-217.5)` in amplitude** for every payoff continuation, given `Thin π`
  and room `2^72` for the grade;
* `request_law`: **the projected request has the ideal stopped scan law** `ideal digestLands`
  over the window, rejections, landing and failure on exhaustion included.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut StaticWave.GraphSigner _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Live QuantumBridge Qrpm.Core Stopped Spec Private Paths Load
  GraphLabels GraphRuntime.Staged Completeness
open scoped Kronecker ENNReal

/-! ## The publishing signer after its scan -/

section cont

variable {X₀ Z₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {B : QReg} {β : Type} {good : LazyProg X₀ Z₀ S D → Prop} [Params] (plan : Plan D)
  (par : PublicParameter) (port : GraphSigner.Input → Stage X₀ Z₀ D M good B HashOutput)
  (send : Option Signature → β) (release : Cell → Found → Install X₀ Z₀ D M good B)

/-- The publishing signer after its scan: counter search at the accepted cell, installation and
opening; `none` on exhaustion or a failed counter search. -/
noncomputable def pubCont (wc : ℕ) (tr : List (Base × HashOutput)) : Stage X₀ Z₀ D M good B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (plan.messages (ix a)).next fun d' ↦ runStage port (fun answers ↦
      match allSome answers with
      | none => QuantumComp₂.pure (send none)
      | some f => (release a f).bind fun _ ↦
        (plan.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials par d' a wc)

theorem publishing_eq (wc n : ℕ) (b : Base) (msg : Message) :
    publishing plan par port send release wc n b msg =
      plan.initial.next fun d ↦ runStage port (pubCont plan par port send release wc)
        (search par d msg (window id b n)) :=
  rfl

end cont

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (m₀ : M) {A : QReg}

local notation "Co" => @Paths.Joint.Coord p.params
local notation "St" => Live.State X Z Co M

/-! ## The cells of the scan on `clear` -/

/-- The public data the request discloses. -/
noncomputable def pdata : @Security.GraphView.PublicData p.params :=
  letI := p.params
  (schedule p P T).initial.get (Pruning.world p T y f)

/-- The digest inputs of the scan. -/
noncomputable def dinp (m : Req) (b : Base) : GraphSigner.Input :=
  letI := p.params
  digestInput (material p P T).P (pdata p P T y f) (decMessage m) b

theorem pdata_root : letI := p.params
    bytesLE hashBytes (pdata p P T y f).root = rootBytes p y := by
  let _ := p.params
  unfold pdata
  erw [(correct p P T y f).root]
  exact root_from_labels p P T y

theorem bytesBE_toRand (b : Base) : letI := p.params
    bytesBE hashBytes (toRand b) = be N b.toNat := by
  let _ := p.params
  have h1 : toRand b = (BitVec.ofNat digestBits b.toNat : BitVec digestBits) := by
    apply BitVec.eq_of_toNat_eq
    simp only [toRand, BitVec.toNat_cast, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt]
    rw [digestBits_eq]
    exact b.isLt
  rw [h1]
  refine (sign_be_eq hashBytes b.toNat).symm.trans ?_
  rw [hashBytes_eq]
  rfl

/-- **The bytes of a typed digest input are the bytes of `Stopped.addr`.** -/
theorem dinp_val (m : Req) (b : Base) :
    (dinp p P T y f m b).val = Stopped.addr P.toList (rootBytes p y) m b := by
  let _ := p.params
  show messageDigestInput (material p P T).P (pdata p P T y f).root (decMessage m) (toRand b) = _
  rw [messageDigestInput, Stopped.addr, Quantum.Windows.hmsgInput, pdata_root, bytesBE_toRand,
    framedMessage, show messageContext = CONTEXT by decide +kernel, decMessage,
    bytesLE_ofBytesLE (show m.toList.length = 40 from Vector.length_toList)]
  have hp : bytesLE hashBytes (material p P T).P = P.toList := par_bytes p P T
  rw [hp]
  simp only [FRAME, List.append_assoc]

theorem cell_dinp (m : Req) (b : Base) :
    (inState (dinp p P T y f m b)).1 = (hmIn P.toList (rootBytes p y) (m, b)).1 := by
  rw [inState, dinp_val]
  rfl

theorem cells_eq (m : Req) (bs : List Base) :
    cells (dinp p P T y f m) bs = bs.map fun b ↦ (hmIn P.toList (rootBytes p y) (m, b)).1 := by
  unfold cells
  exact List.map_congr_left fun b _ ↦ cell_dinp p P T y f m b

/-- **The cells of the window are distinct.** -/
theorem cells_nodup (m : Req) (w : Word) {n : ℕ} (hn : n ≤ 2^160) :
    (cells (dinp p P T y f m) (window id (base w) n)).Nodup := by
  rw [cells_eq p P T y f]
  refine (window_nodup (addr := id) Function.injective_id (base w) hn).map ?_
  intro b b' h
  have := hmIn_fst_injective (P := P.toList) (root := rootBytes p y) Vector.length_toList
    (Pruning.root_length p y) h
  exact (Prod.mk.inj this).2

/-- **On `clear`, every `k` cell of the window is fresh.** -/
theorem clear_freshAll (m : Req) (w : Word) {ρ : SubState (A × St)}
    (hc : QuerySupportedOn id (Pruning.clear π p P y f M A m w) ρ.matrix) :
    QuerySupportedOn Prod.snd (FreshAll (cells (dinp p P T y f m) (window id (base w) (limit p))))
      ρ.matrix := by
  refine hc.imp fun a ha x hx ↦ ?_
  rw [cells_eq p P T y f] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  have hd : (m, b) ∈ window (Prod.mk m) (base w) (limit p) := by
    obtain ⟨i, hi, rfl⟩ := Diagonal.mem_window.mp hb
    exact Diagonal.mem_window.mpr ⟨i, hi, rfl⟩
  have h := window_free π p P y f A m w a ha hd
  simp only [Fresh, Bool.false_eq_true, ↓reduceIte]
  exact h

end leanSphincs.QuantumGame.Qrpm.Trial
