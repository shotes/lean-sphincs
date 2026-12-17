module

public import Proof.Qrpm.Multi.ReachedGrade
public import Proof.Qrpm.Multi.Tail
public import Proof.Qrpm.Multi.PreparedHardware
public import Proof.Qrpm.Multi.RequestFactor
public import Proof.Qrpm.Multi.BookBase

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security Keyed Shared GraphRuntime.Staged DeployTrial Pages _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] {n : ℕ} {π : Equiv.Perm (X × Z)}
  {p : Profile} {A : Fin n → Word} {w : @World p.params n} {t : SpongeKeys X Z}
  {us : Req → Mark M} {m₀ : Fin n → M} {u : Fin n} {m : Req} {D : QReg}
  {C c r : ℕ} {j : Fin n → @Journal p.params} {L : List Trial.Call}
  {cl : CtxJ n} {ρ σ : SubState (D × @Storeₙ p.params M n)}

local notation "T" => (@table p.params n w)
local notation "Y" => (@ys p.params n w)
local notation "K" => (@fs p.params n w)
local notation "Reg" => (@gReg p.params n (mats p A T) Y π t)
local notation "I₀" => ((∅ : Finset (@Coord p.params n)), m₀)
local notation "Inp" => Trial.dinp p (A u) (T u) (Y u) K m
local notation "Bs" z:arg => window id (base z) (limit p)

/-- The scalar registry of the selected user lies inside the three global trial sets. -/
theorem selected_sub (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
    (w : @World p.params n) (u : Fin n) (t : SpongeKeys X Z) :
    letI := p.params
    RegLe (reg π p (A u) (table w u) (ys w u) t) (gReg (mats p A (table w)) (ys w) π t) :=
  letI := p.params
  reg_le_gReg p A (table w) (ys w) π t u

/-- A nonzero stopped prefix appends precisely one journal page (including on exhaustion),
updates only the originating memo cell and consumes one attempt. -/
theorem valid_reached (hu : UsableAll π p A T Y K t) {z : Word} (hm : cl.2 (u,m) = none)
    (hfit : FitsJ π p A T Y t j cl.1 cl.2) (hsav : SavedJ π p A T Y K j L)
    (hroom : RoomJ π p A T Y K C c (r+1) L ρ)
    (hst : letI := p.params; StateJ π p A T Y K t Reg (batchesJ j) L ρ)
    (hfresh : letI := p.params; QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells Inp (Bs z))) ρ.matrix)
    {tr : List (Base × HashOutput)}
    (hr : letI := p.params; Trial.Reached I₀ π (Guards.first π p A T Y K t)
      (Guards.second π p A T Y K t) (Book.upd π) Inp (liftMark u (us m)) digestLands
      (Book.initialHist π L) (Bs z) ρ tr σ) :
    letI := p.params
    let o := responseₙ π p A w t u tr
    Cut.wt σ = 0 ∨ (Inv3 Reg t σ.matrix ∧
      ValidJ π p A T Y K t Reg C c (pushAt j u (page π p (A u) (T u) (Y u) K t m z tr))
        (cl.1 ++ [(u,m,o)]) (Function.update cl.2 (u,m) (some z)) r
        (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post σ o)) := by
  let _ := p.params
  have hL := hroom.pages
  rw [Nat.succ_mul] at hL
  rcases Guards.reached_page π p A T Y K t I₀ (liftMark u (us m)) u m z j L ρ hsav hst
    (by omega) hfresh hr with hz | ⟨L',a,rfl,hc,hsub,hlen,hoff,hσ⟩
  · exact Or.inl hz
  let tr := grindR digestLands (Trial.yq π Inp a) (Bs z)
  have hv := page_valid π p (A u) (T u) (Y u) K t (hu.user u).ok.2.2.2.2.2.1 m z (Trial.yq π Inp a)
  refine Or.inr ⟨hσ.fixed, validJ_tail hu.capJ_injective hu.offW_fullJ (selected_sub π p A w u t)
    z tr ?_ (hsav.push (t := t) hsub hoff u m z a hc) hroom hlen hσ ?_ _⟩
  · rw [responseₙ_eq, responseR_eq_reply π p (A u) (T u) (Y u) K t m z]
    exact Fitsₙ.push hfit u (page π p (A u) (T u) (Y u) K t m z tr) hv hm
  · intro g hg
    have h := Guards.reached_grade hr g hg
    rw [Trial.length_window] at h
    exact h

end leanSphincs.QuantumGame.Multi.Qrpm
