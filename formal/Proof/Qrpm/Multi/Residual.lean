module

public import Proof.Qrpm.Multi.RegFree
public import Proof.Qrpm.Multi.ContactMass

@[expose] public section

/-!
# The keyed contact residual: sector splits and clear restrictions

The multi-user analogue of `Assembly/ShadowResidual` for the keyed contact residual
`keyedResidual` (the keyed award whose terminal payoff is the weight of a contact set `J` after the
judge), on the **common** database of all users.

* **Partitions** (`awardK_partition`): a partition compatible with the keyed game (`CompatibleK`)
  splits the keyed award of every terminal effect that splits.
* **Registry partitions** (`awardK_keep_split3`, `keyedResidual_split3`): when the signing blocks of
  all users and the judge charge only off a registry `B`, the clear family and the contact set are
  invariant off `B`, then on a substate without empty decompressed cell the residual is the sum over
  the tables on `B` of the residuals on the sector cuts.
* **Contact is invariant off a registry avoiding the hidden rows** (`contact_invariant`); for the
  global contact set `contactSetₙ`, on every user's path off the registry
  (`contactSetₙ_invariant`).
* **Restricting the clear family by a classical predicate** only lowers the residual
  (`keyedResidual_thin`), in particular to clean windows (`contact_clearOffₙ_le`).
* **The joint residual** `contactWithₙ` (`contactAtₙ` at any substate): one stage of its split
  (`contact_split_regₙ`), and the three stage disintegrations at the trial registries
  `(∅, R, ∅)`, `(∅, ∅, R)`, `(C, ∅, ∅)` indexed by `↥R → Z` and `↥C → X` (`contact_split_k`,
  `contact_split_k'`, `contact_split_h`): the `cr1`, `cr2`, `cr3` fields of `Stages`, with `mono` from
  `contact_clearOffₙ_le`.
-/

open IPFunctor
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Load _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.FixedSplit
open Spec Private QuantumBridge Stopped StaticWave StaticWave.Triple StaticWave.GraphSigner
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open StaticWave.Cut (retain)
open GraphRuntime.Staged.Pruning (keepPay keepPay_split payoff_keepPay)
open Keyed (Memo Key)

/-! ## Partitions of the keyed award -/

section partition

variable {X' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z']
  {S : Type} {D : S → Type} {M : Type} {B C : QReg} {α β ι : Type}
  {good : LazyProg X' Z' S D → Prop} {I : Type} {n : ℕ} {ports : I → SpongePort}
  {R : QuantumRuntime (recHwSpec X' Z' S M)} {v : (s : S) → D s}
  {sg : Word → Fin n → Stopped.Answer (tmplSpec X' Z' S D M good)}
  {suffix : α → QComp (recHwSpec X' Z' S M) B C β}
  {G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D)} {parts : Cut.Partition R.D ι}

/-- **A compatible partition splits the keyed award** of every splitting terminal effect, at every
memo. -/
theorem awardK_partition (hc : CompatibleK ports R v sg suffix G parts)
    (F : α → SubState (B × R.D) → ℝ≥0∞)
    (hf : ∀ a ρ, F a (parts.cut (A := B) none ρ) = ∑' i, F a (parts.cut (A := B) (some i) ρ))
    {A : QReg} (x : QComp (taggedSpec n (wires ports X' Z')) A B α)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.award ports R v sg G F x t (parts.cut none ρ) =
      ∑' i, Keyed.award ports R v sg G F x t (parts.cut (some i) ρ) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact hf a ρ
  | primBind A B o k ih =>
    let d := (LocalSig.Interp.instruments o).frame R.D
    let f := fun b ↦ Keyed.award ports R v sg G F (k b) t
    change (∑' b, f b (d.post (parts.cut none ρ) b)) =
      ∑' i, ∑' b, f b (d.post (parts.cut (some i) ρ) b)
    rw [tsum_comm]
    simp_rw [show ∀ i b, d.post (parts.cut i ρ) b =
      parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b) from fun i b ↦ hc.prim o i ρ b]
    exact tsum_congr fun b ↦ ih b hc F hf t (d.post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact parts.across (A := A) (B := QReg.of (wires ports X' Z' i × E)) _
        (hc.direct i E e) (fun r ↦ Keyed.award ports R v sg G F (k r) t)
        (fun r ↦ ih r hc F hf t) ρ
    | sign u m =>
      have split (w : Word) (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) :
          (∑' r, Keyed.award ports R v sg G F (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut none σ) r)) =
          ∑' i, ∑' r, Keyed.award ports R v sg G F (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut (some i) σ) r) :=
        parts.across (A := A) (B := QReg.of (U × E)) _ (hc.sign u m E e w)
          (fun r ↦ Keyed.award ports R v sg G F (k r) t') (fun r ↦ ih r hc F hf t') σ
      let pay := fun (w : Word) (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) ↦
        ∑' r, Keyed.award ports R v sg G F (k r) t' ((Keyed.request R v sg u m E e w).post σ r)
      let next := fun σ ↦ match t (u, m) with
        | some w => pay w t σ
        | none => avg fun w ↦
            pay w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) σ)
      have he (σ : SubState (A × R.D)) : Keyed.award ports R v sg G F
          (QuantumComp₂.queryBind (.sign u m) E e k) t σ = next σ := by
        erw [Keyed.award.eq_4 ports R v sg G F A t σ u m E e (fun b ↦ k b.down)]
        unfold next
        cases t (u, m) <;> rfl
      refine (he _).trans (Eq.trans ?_ (tsum_congr fun i ↦ (he (parts.cut (some i) ρ)).symm))
      unfold next
      cases t (u, m) with
      | some w => exact split w t ρ
      | none =>
        dsimp only
        rw [← Cut.avg_tsum]
        simp_rw [hc.clear]
        exact avg_congr fun w ↦ split w _ _

end partition

/-! ## Registry partitions of the keyed contact award -/

section registry

variable {X' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z']
  [AddCommGroup X'] [AddCommGroup Z'] [Nonempty X'] [Nonempty Z']
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (B : Registry X' Z')
  (κ : (recHwSpec X' Z' S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)
  {D : S → Type} {good : LazyProg X' Z' S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Fin n → Stopped.Answer (tmplSpec X' Z' S D M good)) {C : QReg}
  {α β : Type} (suffix : α → QComp (recHwSpec X' Z' S M) U C β)
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × (runtimeR (X := X') (Z := Z') m₀).D))
  (J : Set (HwReg X' Z' (Finset S × M)))

include hκ in
/-- **The keyed contact award disintegrates over a registry partition**: zero-charge signing blocks
of all users and terminal suffix, a clear family and a contact set both invariant off `B`. -/
theorem awardK_keep_split3
    (hsign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) κ' w, Invariant B (G A κ' w))
    (hJ : Invariant B {x : C × HwReg X' Z' (Finset S × M) | x.2 ∈ J})
    (x : QComp (taggedSpec n (wires ports X' Z')) U U α) (t : Keyed.Memo (Keyed.Key n))
    (ρ : SubState (U × (runtimeR (X := X') (Z := Z') m₀).D)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    Keyed.award ports (runtimeR m₀) v sg G (fun a ↦ keepPay (runtimeR m₀) (suffix a) J) x t ρ =
      ∑' tab : RegTab B, Keyed.award ports (runtimeR m₀) v sg G
        (fun a ↦ keepPay (runtimeR m₀) (suffix a) J) x t
        (Sector.ecut (secSet3 (Finset S × M) B (extend3 B tab)) ρ) := by
  have h := awardK_partition (compatible3K m₀ B κ hκ ports v sg suffix G hsign hfinal hG)
    (fun a ↦ keepPay (runtimeR m₀) (suffix a) J)
    (fun a σ ↦ keepPay_split (runtimeR m₀) (suffix a) J _
      (regPartition_preserves_run₂ m₀ B κ hκ _ (hfinal a))
      (fun j τ ↦ retain_ecut3 _ (on_partEvent3 B j) (fun _ ↦ Iff.rfl) hJ τ) σ) x t ρ
  have e : (regPartition (Finset S × M) B).cut none ρ = ρ := ecut_none_of_decNoBot B hρ
  rw [e] at h
  exact h

end registry

/-! ## Contact off a registry -/

section contact

variable {X' Z' N : Type} {Q : QReg}

/-- **Contact is invariant off a registry avoiding the hidden rows**: it reads the live databases
only at hidden rows, and the hardwire. -/
theorem contact_invariant {B : Registry X' Z'} {Hh : Set Z'} {Hk Hk' : Set X'}
    (hH : ∀ z ∈ Hh, z ∉ B.1) (hK : ∀ x ∈ Hk, x ∉ B.2.1) (hK' : ∀ x ∈ Hk', x ∉ B.2.2) :
    Invariant B {x : Q × HwReg X' Z' N | x.2 ∈ Qrpm.ShadowContact.Contact Hh Hk Hk'} := by
  have key : ∀ s s' : HwReg X' Z' N, Agree B s s' →
      s ∈ Qrpm.ShadowContact.Contact Hh Hk Hk' → s' ∈ Qrpm.ShadowContact.Contact Hh Hk Hk' := by
    rintro s s' ⟨h1, h2, h3, h4⟩ hs
    rcases hs with ⟨z, hz, hW, hd⟩ | ⟨x, hx, hW, hd⟩ | ⟨x, hx, hW, hd⟩
    · exact .inl ⟨z, hz, by rw [← h4]; exact hW, by rw [← h1 z (hH z hz)]; exact hd⟩
    · exact .inr (.inl ⟨x, hx, by rw [← h4]; exact hW, by rw [← h2 x (hK x hx)]; exact hd⟩)
    · exact .inr (.inr ⟨x, hx, by rw [← h4]; exact hW, by rw [← h3 x (hK' x hx)]; exact hd⟩)
  rintro a b ⟨-, hab⟩
  exact ⟨key _ _ hab, key _ _ ⟨fun z hz ↦ (hab.1 z hz).symm, fun x hx ↦ (hab.2.1 x hx).symm,
    fun x hx ↦ (hab.2.2.1 x hx).symm, hab.2.2.2.symm⟩⟩

end contact

/-! ## The keyed contact residual -/

section residual

variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (m₀ : Finset S × M) (v : (s : S) → D s) (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  {A C : QReg} {α β : Type} (J : Set (HwReg X Z (Finset S × M)))

/-- **Restricting the clear family by a classical predicate** only lowers the keyed residual. -/
theorem keyedResidual_thin {B : QReg} (judge : α → QComp (recHwSpec X Z S M) B C β)
    (ok : Key n → Word → Prop) (G : ∀ A : QReg, Key n → Word → Set (A × HwReg X Z (Finset S × M)))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    keyedResidual ports m₀ v sg judge J (fun A κ w ↦ {a | ok κ w ∧ a ∈ G A κ w}) x t ρ ≤
      keyedResidual ports m₀ v sg judge J G x t ρ :=
  Keyed.award_thin ports (runtimeR m₀) v sg G _ ok x t ρ fun _ ↦ payoff_keepPay _ _ _

/-- **The keyed residual disintegrates over a registry partition.** -/
theorem keyedResidual_split3 (B : Registry X Z) (κ : (recHwSpec X Z S M).Port → ℕ)
    (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)
    (judge : α → QComp (recHwSpec X Z S M) U C β)
    (hsign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (judge a) (portCharge κ) 0)
    (G : ∀ A : QReg, Key n → Word → Set (A × HwReg X Z (Finset S × M)))
    (hG : ∀ (A : QReg) κ' w, Invariant B (G A κ' w))
    (hJ : Invariant B {x : C × HwReg X Z (Finset S × M) | x.2 ∈ J})
    (x : QComp (taggedSpec n (wires ports X Z)) U U α) (t : Memo (Key n))
    (ρ : SubState (U × HwReg X Z (Finset S × M))) (hρ : TotalDB.DecNoBot ρ.matrix) :
    keyedResidual ports m₀ v sg judge J G x t ρ =
      ∑' tab : RegTab B, keyedResidual ports m₀ v sg judge J G x t
        (Sector.ecut (secSet3 (Finset S × M) B (extend3 B tab)) ρ) :=
  awardK_keep_split3 m₀ B κ hκ ports v sg judge G J hsign hfinal hG hJ x t ρ hρ

end residual

/-! ## The joint contact residual -/

section joint

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  {n P : ℕ} (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M) (m₀ : Fin n → M)
  (b : Multi.Adversary n P Parallel.Rpm)

/-- The joint keyed contact residual at any keyed clear family, contact set and substate. -/
noncomputable def contactWithₙ (J : Set (@Storeₙ p.params M n))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (ρ : SubState (U × @Storeₙ p.params M n)) : ℝ≥0∞ :=
  letI := p.params
  keyedResidual id (∅, m₀) w (issueAt π p A w us) (judgeₙ π p A w) J G (userAt π p A w b)
    (fun _ ↦ none) ρ

theorem contactAtₙ_eq (J : Set (@Storeₙ p.params M n))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n)) :
    contactAtₙ π p A w us m₀ b J G = contactWithₙ π p A w us m₀ b J G (entryAt π p A w m₀) :=
  rfl

variable {π p A w}

/-- **Global contact is invariant off a registry avoided by every user's path**: its hidden rows
are the frozen rows of the users' paths. -/
theorem contactSetₙ_invariant {Bg : Registry X Z} (hpath : PathOffₙ π p A w Bg) (Q : QReg) :
    Invariant Bg {x : Q × @Storeₙ p.params M n | x.2 ∈ contactSetₙ π p A w} := by
  let _ := p.params
  refine contact_invariant (fun z hz ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨i, r, rfl⟩ := union_h_witness π (matsAt p A w) (ys w) (fs w) hz.2
    exact (hpath i r).1
  · obtain ⟨i, r, rfl⟩ := union_k_witness π (matsAt p A w) (ys w) (fs w) hx.2
    exact (hpath i r).2.1
  · obtain ⟨i, r, rfl⟩ := union_k'_witness π (matsAt p A w) (ys w) (fs w) hx.2
    exact (hpath i r).2.2


/-- **Restricting to clean windows** only lowers the joint residual: the `mono` field. -/
theorem contact_clearOffₙ_le (Bg : Registry X Z) (J : Set (@Storeₙ p.params M n))
    (ρ : SubState (U × @Storeₙ p.params M n)) :
    contactWithₙ π p A w us m₀ b J (clearOffₙ π p A w Bg) ρ ≤
      contactWithₙ π p A w us m₀ b J (clearAt π p A w) ρ := by
  let _ := p.params
  exact keyedResidual_thin id (∅, m₀) w (issueAt π p A w us) J (judgeₙ π p A w)
    (CleanK π p A w Bg) (clearAt π p A w) (userAt π p A w b) (fun _ ↦ none) ρ

/-- **One stage of the split of the joint residual.** For a registry avoided by every user's path,
a keyed clear family and a contact set invariant off it, from any substate without empty
decompressed cell. -/
theorem contact_split_regₙ {Bg : Registry X Z} (hpath : PathOffₙ π p A w Bg)
    (J : Set (@Storeₙ p.params M n))
    (hJ : Invariant Bg {x : U × @Storeₙ p.params M n | x.2 ∈ J})
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant Bg (G B κ w')) (ρ : SubState (U × @Storeₙ p.params M n))
    (hρ : TotalDB.DecNoBot ρ.matrix) :
    contactWithₙ π p A w us m₀ b J G ρ =
      ∑' t : RegTab Bg, contactWithₙ π p A w us m₀ b J G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) Bg (extend3 Bg t)) ρ) := by
  let _ := p.params
  exact keyedResidual_split3 id (∅, m₀) w (issueAt π p A w us) J Bg (regCharge Bg)
    (regCharge_off Bg) (judgeₙ π p A w) (fun u m E e z ↦ issueAt_reg_free us hpath z u m E e)
    (fun o ↦ judgeₙ_reg_free π p A w Bg o) G hG hJ (userAt π p A w b) (fun _ ↦ none) ρ hρ

/-- **The `k` stage** at the rates `R`: the residuals of the `k` sectors sum to the residual. -/
theorem contact_split_k {R : Finset X} (hpath : PathOffₙ π p A w (∅, R, ∅))
    (J : Set (@Storeₙ p.params M n))
    (hJ : Invariant (∅, R, ∅) {x : U × @Storeₙ p.params M n | x.2 ∈ J})
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (∅, R, ∅) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' a : ↥R → Z, contactWithₙ π p A w us m₀ b J G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (∅, R, ∅)
          (extend3 (∅, R, ∅) (nilFn, a, nilFn))) ρ) =
      contactWithₙ π p A w us m₀ b J G ρ := by
  rw [contact_split_regₙ us m₀ b hpath J hJ G hG ρ hρ, tsum_regTab_k]

/-- **The `k'` stage** at the middle rates `R`. -/
theorem contact_split_k' {R : Finset X} (hpath : PathOffₙ π p A w (∅, ∅, R))
    (J : Set (@Storeₙ p.params M n))
    (hJ : Invariant (∅, ∅, R) {x : U × @Storeₙ p.params M n | x.2 ∈ J})
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (∅, ∅, R) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' b' : ↥R → Z, contactWithₙ π p A w us m₀ b J G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (∅, ∅, R)
          (extend3 (∅, ∅, R) (nilFn, nilFn, b'))) ρ) =
      contactWithₙ π p A w us m₀ b J G ρ := by
  rw [contact_split_regₙ us m₀ b hpath J hJ G hG ρ hρ, tsum_regTab_k']

/-- **The `h` stage** at the caps `C`. -/
theorem contact_split_h {C : Finset Z} (hpath : PathOffₙ π p A w (C, ∅, ∅))
    (J : Set (@Storeₙ p.params M n))
    (hJ : Invariant (C, ∅, ∅) {x : U × @Storeₙ p.params M n | x.2 ∈ J})
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (C, ∅, ∅) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' c : ↥C → X, contactWithₙ π p A w us m₀ b J G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (C, ∅, ∅)
          (extend3 (C, ∅, ∅) (c, nilFn, nilFn))) ρ) =
      contactWithₙ π p A w us m₀ b J G ρ := by
  rw [contact_split_regₙ us m₀ b hpath J hJ G hG ρ hρ, tsum_regTab_h]

/-- The global contact set version of the `k` stage. -/
theorem contactSetₙ_split_k {R : Finset X} (hpath : PathOffₙ π p A w (∅, R, ∅))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (∅, R, ∅) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' a : ↥R → Z, contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (∅, R, ∅)
          (extend3 (∅, R, ∅) (nilFn, a, nilFn))) ρ) =
      contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G ρ :=
  contact_split_k us m₀ b hpath _ (contactSetₙ_invariant hpath U) G hG ρ hρ

/-- The global contact set version of the `k'` stage. -/
theorem contactSetₙ_split_k' {R : Finset X} (hpath : PathOffₙ π p A w (∅, ∅, R))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (∅, ∅, R) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' b' : ↥R → Z, contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (∅, ∅, R)
          (extend3 (∅, ∅, R) (nilFn, nilFn, b'))) ρ) =
      contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G ρ :=
  contact_split_k' us m₀ b hpath _ (contactSetₙ_invariant hpath U) G hG ρ hρ

/-- The global contact set version of the `h` stage. -/
theorem contactSetₙ_split_h {C : Finset Z} (hpath : PathOffₙ π p A w (C, ∅, ∅))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant (C, ∅, ∅) (G B κ w'))
    (ρ : SubState (U × @Storeₙ p.params M n)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    ∑' c : ↥C → X, contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) (C, ∅, ∅)
          (extend3 (C, ∅, ∅) (c, nilFn, nilFn))) ρ) =
      contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G ρ :=
  contact_split_h us m₀ b hpath _ (contactSetₙ_invariant hpath U) G hG ρ hρ

end joint

end leanSphincs.QuantumGame.Multi.Qrpm
