module

public import Proof.Qrpm.Assembly.ShadowContactGame
public import Proof.Qrpm.Assembly.FixedSplitQrpm
public import Proof.Quantum.StaticWave.AwardSplit

@[expose] public section

/-!
# The contact residual of the QRPM cut

`residual G ρ` is the pruned game of the QRPM cut (`Cut.award`, projections on first requests
only, clear family `G`) whose terminal payoff is the weight of **contact** after the verification:
`∑' r, wt (retain {x | x.2 ∈ J} (post of judge))`, with `J = Joint.contactSet` of the actual world.

* `residual_thin`: thinning the clear family by a classical predicate only lowers the residual.
* `residual_split_reg`: for a registry `B` avoided by the actual path (`PathOff`), a clear family
  invariant off `B`, and a substate without empty decompressed cell, the residual is the sum over
  the tables on `B` of the residuals on the sector cuts (`Cut.award_partition`; the terminal split
  uses that contact looks only at frozen cells, which are off `B`: `contactJ_invariant`).
* `allMasks_world`, `noContact_of_not_mem_contactJ`, `contactJ_of_not_enabled`,
  `residual_eq_zero_of_not_enabled`: the hidden rows are those of `frozen (material p P T) π y f`;
  outside contact the live databases are free on them; on a disabled world there is no contact.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.Triple QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid FixedSplit
open scoped ENNReal Classical

/-! ## Generic contact payoffs -/

section keep

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {M' : Type} {B C : QReg} {β ι : Type}
  (R : QuantumRuntime (recHwSpec X Z S M'))

/-- The weight of `J` after a run of `x`, summed over the outcomes. -/
noncomputable def keepPay (x : QComp (recHwSpec X Z S M') B C β) (J : Set R.D)
    (τ : SubState (B × R.D)) : ℝ≥0∞ :=
  ∑' r, Cut.wt (Cut.retain {a | a.2 ∈ J} ((R.run₂ .instruments x).post τ r))

theorem payoff_keepPay (x : QComp (recHwSpec X Z S M') B C β) (J : Set R.D) :
    Cut.Payoff (keepPay R x J) :=
  Cut.Payoff.instrument _ _ fun _ ↦ Cut.Payoff.restrict ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩ _

theorem keepPay_empty (x : QComp (recHwSpec X Z S M') B C β) (τ : SubState (B × R.D)) :
    keepPay R x ∅ τ = 0 := by
  unfold keepPay
  refine tsum_eq_zero_iff.2 fun r ↦ ?_
  rw [Cut.wt_retain]
  exact Finset.sum_eq_zero fun a _ ↦
    Set.indicator_of_notMem (s := {a : C × R.D | a.2 ∈ (∅ : Set R.D)}) (fun h ↦ Set.notMem_empty a.2 h) _

/-- **A contact payoff disintegrates** over a partition preserved by the run and commuting with
the retention of `J`. -/
theorem keepPay_split (x : QComp (recHwSpec X Z S M') B C β) (J : Set R.D)
    (parts : Cut.Partition R.D ι) (hd : parts.preserves (A := B) (B := C) (R.run₂ .instruments x))
    (hJ : ∀ j (τ : SubState (C × R.D)), Cut.retain {a | a.2 ∈ J} (parts.cut j τ) =
      parts.cut j (Cut.retain {a | a.2 ∈ J} τ)) (τ : SubState (B × R.D)) :
    keepPay R x J (parts.cut none τ) = ∑' i, keepPay R x J (parts.cut (some i) τ) := by
  unfold keepPay
  simp only [fun i r ↦ hd i τ r, hJ, parts.split]
  exact tsum_comm

theorem keepPay_eq_zero (x : QComp (recHwSpec X Z S M') B C β) {J : Set R.D} (hJ : J = ∅)
    (τ : SubState (B × R.D)) : keepPay R x J τ = 0 := by
  subst hJ
  exact keepPay_empty R x τ

end keep

section keepReg

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  (m₀ : Finset S × M') (B : Registry X Z)
  (κ : (recHwSpec X Z S M').Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M') B i)
  {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M' good)) {C : QReg} {α β : Type}
  (suffix : α → QComp (recHwSpec X Z S M') U C β)
  (G : ∀ A : QReg, Req → Word → Set (A × (runtimeR (X := X) (Z := Z) m₀).D))
  (J : Set (HwReg X Z (Finset S × M')))

include hκ in
/-- **The contact award disintegrates over a registry partition**: zero-charge requests and
verification, a clear family and a contact set both invariant off `B`. -/
theorem award_keep_split3
    (hsign : ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) m w, Invariant B (G A m w))
    (hJ : ∀ A : QReg, Invariant B {x : A × HwReg X Z (Finset S × M') | x.2 ∈ J})
    (x : QComp (spec (wires ports X Z)) U U α) (t : Cut.Memo)
    (ρ : SubState (U × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    Cut.award ports (runtimeR m₀) v sg G (fun a ↦ keepPay (runtimeR m₀) (suffix a) J) x t ρ =
      ∑' tab : RegTab B, Cut.award ports (runtimeR m₀) v sg G
        (fun a ↦ keepPay (runtimeR m₀) (suffix a) J) x t
        (Sector.ecut (secSet3 (Finset S × M') B (extend3 B tab)) ρ) := by
  have h := Cut.award_partition ports (runtimeR m₀) v sg G
    (fun a ↦ keepPay (runtimeR m₀) (suffix a) J) (regPartition (Finset S × M') B) suffix
    (compatible3 m₀ B κ hκ ports v sg suffix G hsign hfinal hG)
    (fun a σ ↦ keepPay_split (runtimeR m₀) (suffix a) J _
      (regPartition_preserves_run₂ m₀ B κ hκ _ (hfinal a))
      (fun j τ ↦ retain_ecut3 _ (on_partEvent3 B j) (fun _ ↦ Iff.rfl) (hJ C) τ) σ) x t ρ
  have e : (regPartition (Finset S × M') B).cut none ρ = ρ := ecut_none_of_decNoBot B hρ
  rw [e] at h
  exact h

end keepReg

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- Contact in the actual world: a live cell at a frozen key not yet installed. -/
noncomputable def contactJ : Set (Store p M) :=
  Joint.contactSet (M := M) π p P (world p T y f)

/-- **The terminal payoff**: the contact weight after the verification of the output `o`. -/
noncomputable def contactPay (o : Output) : SubState (U × Store p M) → ℝ≥0∞ :=
  letI := p.params
  keepPay (oracle p m₀) (judge π p P T y f uv o) (contactJ (M := M) π p P T y f)

/-- **The contact residual** of the QRPM cut with clear family `G`. -/
noncomputable def residual (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (ρ : SubState (U × Store p M)) : ℝ≥0∞ :=
  letI := p.params
  Cut.award id (oracle p m₀) (world p T y f) (issue π p P T us) G
    (contactPay π p P T y f uv m₀) (user π p P T y b) (fun _ ↦ none) ρ

theorem payoff_contactPay (o : Output) : Cut.Payoff (contactPay π p P T y f uv m₀ o) :=
  letI := p.params
  payoff_keepPay _ _ _

/-- **Thinning the clear family** by a classical predicate only lowers the residual. -/
theorem residual_thin (ok : Req → Word → Prop) (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (ρ : SubState (U × Store p M)) :
    residual π p P T y f us uv m₀ b (fun A m w ↦ {a | ok m w ∧ a ∈ G A m w}) ρ ≤
      residual π p P T y f us uv m₀ b G ρ := by
  let _ := p.params
  exact Cut.award_thin id (oracle p m₀) (world p T y f) (issue π p P T us) G
    (contactPay π p P T y f uv m₀) ok (user π p P T y b) (fun _ ↦ none) ρ
    (payoff_contactPay π p P T y f uv m₀)

/-! ## The hidden rows of the actual world -/

/-- **The full frozen register of the actual world** is `frozen (material p P T) π y f`. -/
theorem allMasks_world :
    letI := p.params
    Joint.allMasks π p P (world p T y f) = frozen (material p P T) π y f := by
  let _ := p.params
  simp only [Joint.allMasks, world, Joint.table_assign, Joint.ys_assign, Joint.fs_assign]

/-- On an enabled world, outside contact the live databases are free on the rows of
`frozen (material p P T) π y f` not yet installed. -/
theorem noContact_of_not_mem_contactJ (he : Joint.enabled π p P (world p T y f))
    {s : Store p M} (hs : s ∉ contactJ π p P T y f) :
    letI := p.params
    Shadow.NoContact (frozen (material p P T) π y f) s.2.1 s.1 := by
  let _ := p.params
  rw [← allMasks_world π p P T y f]
  exact Joint.noContact_of_not_mem_contactSet π p P he hs

/-- **On a disabled world there is no contact.** -/
theorem contactJ_of_not_enabled (he : ¬Joint.enabled π p P (world p T y f)) :
    contactJ (M := M) π p P T y f = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨z, hz, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩)
  · exact he hz.1
  · exact he hx.1
  · exact he hx.1

theorem contactPay_of_not_enabled (he : ¬Joint.enabled π p P (world p T y f)) (o : Output)
    (σ : SubState (U × Store p M)) : contactPay π p P T y f uv m₀ o σ = 0 := by
  let _ := p.params
  exact keepPay_eq_zero (oracle p m₀) (judge π p P T y f uv o)
    (contactJ_of_not_enabled π p P T y f he) σ

/-- An award with a zero payoff is zero. -/
theorem award_zero {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {S : Type} {D : S → Type} {M' : Type} {A B : QReg} {α : Type}
    {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
    (R : QuantumRuntime (recHwSpec X Z S M')) (v : (s : S) → D s)
    (sg : Word → Answer (tmplSpec X Z S D M' good)) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
    (F : α → SubState (B × R.D) → ℝ≥0∞) (hF : ∀ a σ, F a σ = 0)
    (x : QComp (spec (wires ports X Z)) A B α) (t : Cut.Memo) (ρ : SubState (A × R.D)) :
    Cut.award ports R v sg G F x t ρ = 0 := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact hF a ρ
  | primBind A B o k ih => exact tsum_eq_zero_iff.2 fun b ↦ ih b F hF t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact tsum_eq_zero_iff.2 fun r ↦ ih r F hF t _
    | sign m =>
      erw [Cut.award.eq_4 ports R v sg G F A t ρ m E e (fun b ↦ k b.down)]
      cases t m with
      | some w => exact tsum_eq_zero_iff.2 fun r ↦ ih r F hF t _
      | none =>
        refine (avg_congr fun w ↦ tsum_eq_zero_iff.2 fun r ↦ ih r F hF _ _).trans ?_
        simp only [avg, Finset.sum_const_zero, mul_zero]

/-- **On a disabled world the residual vanishes.** -/
theorem residual_eq_zero_of_not_enabled (he : ¬Joint.enabled π p P (world p T y f))
    (G : ∀ A : QReg, Req → Word → Set (A × Store p M)) (ρ : SubState (U × Store p M)) :
    residual π p P T y f us uv m₀ b G ρ = 0 := by
  let _ := p.params
  exact award_zero id (oracle p m₀) (world p T y f) (issue π p P T us) G _
    (contactPay_of_not_enabled π p P T y f uv m₀ he) _ _ ρ

/-! ## Disintegration over registry partitions -/

/-- **Contact looks only at frozen cells**, which are off a registry avoided by the path. -/
theorem contactJ_invariant (B : Registry X Z)
    (hpath : letI := p.params; PathOff B (material p P T) π y f) (A : QReg) :
    Invariant B {x : A × Store p M | x.2 ∈ contactJ π p P T y f} := by
  let _ := p.params
  have key : ∀ s s' : Store p M, Agree B s s' →
      s ∈ contactJ π p P T y f → s' ∈ contactJ π p P T y f := by
    rintro s s' ⟨h1, h2, h3, h4⟩ hs
    have hm := allMasks_world π p P T y f
    rcases hs with ⟨z, hz, hW, hd⟩ | ⟨x, hx, hW, hd⟩ | ⟨x, hx, hW, hd⟩
    · have hs : ((frozen (material p P T) π y f).1 z).isSome := hm ▸ hz.2
      obtain ⟨r, rfl⟩ := (Joint.frozen_h_isSome (material p P T) π y f _).1 hs
      refine .inl ⟨_, hz, by rw [← h4]; exact hW, by rw [← h1 _ (hpath r).1]; exact hd⟩
    · have hs : ((frozen (material p P T) π y f).2.1 x).isSome := hm ▸ hx.2
      obtain ⟨r, rfl⟩ := (Joint.frozen_k_isSome (material p P T) π y f _).1 hs
      refine .inr (.inl ⟨_, hx, by rw [← h4]; exact hW, by rw [← h2 _ (hpath r).2.1]; exact hd⟩)
    · have hs : ((frozen (material p P T) π y f).2.2 x).isSome := hm ▸ hx.2
      obtain ⟨r, rfl⟩ := (Joint.frozen_k'_isSome (material p P T) π y f _).1 hs
      refine .inr (.inr ⟨_, hx, by rw [← h4]; exact hW, by rw [← h3 _ (hpath r).2.2]; exact hd⟩)
  rintro a b ⟨-, hab⟩
  refine ⟨key _ _ hab, key _ _ ⟨fun z hz ↦ (hab.1 z hz).symm, fun x hx ↦ (hab.2.1 x hx).symm,
    fun x hx ↦ (hab.2.2.1 x hx).symm, hab.2.2.2.symm⟩⟩

/-- **The residual disintegrates over a registry partition.** For a registry `B` avoided by the
actual path, a clear family invariant off `B`, and a substate without empty decompressed cell, the
residual is the sum over the tables on `B` of the residuals on the registry sector cuts. -/
theorem residual_split_reg (B : Registry X Z)
    (hpath : letI := p.params; PathOff B (material p P T) π y f)
    (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (hG : ∀ (A : QReg) m w, Invariant B (G A m w)) (ρ : SubState (U × Store p M))
    (hρ : TotalDB.DecNoBot ρ.matrix) :
    residual π p P T y f us uv m₀ b G ρ =
      ∑' t : RegTab B, residual π p P T y f us uv m₀ b G
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) B (extend3 B t)) ρ) := by
  let _ := p.params
  exact award_keep_split3 (∅, m₀) B (regCharge B) (regCharge_off B) id (world p T y f)
    (issue π p P T us) (judge π p P T y f uv) G (contactJ (M := M) π p P T y f)
    (fun m E e u ↦ issue_reg_free π p P T y f us B hpath m E e u)
    (fun o ↦ judge_reg_free π p P T y f uv B o) hG (contactJ_invariant π p P T y f B hpath)
    (user π p P T y b) (fun _ ↦ none) ρ hρ

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

end
