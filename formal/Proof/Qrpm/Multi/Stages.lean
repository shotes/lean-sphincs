module

public import Proof.Qrpm.Multi.SectorSplit
public import Proof.Qrpm.Multi.Prepared
public import Proof.Qrpm.Multi.SkeletonHits

@[expose] public section

/-!
# The three stages of the global registry (multi-user QRPM)

The stage registries of the global trial registry `gReg`, fixed in the order `k`, `k'`, `h`:

* `stageR₁ = gRates` with registry `stageB1 = (∅, gRates, ∅)`;
* `stageR₂ a = gXis (kOfJ a)` for a `k` table `a` on the rates, registry `stageB2 a = (∅, ∅, ·)`;
* `stageR₃ a b = gCaps (kOfJ a) (kOf'J a b)` for a `k'` table `b` on the middle rates, registry
  `stageB3 a b = (·, ∅, ∅)`.

At the restrictions of a full triple `t = (h, k, k')` the three registries make up `gReg t`
(`stageAll_res`), and the three sector cuts compose to the sector cut of `gReg t` at `t`
(`cut_stages_res`).

**Stage guards** (`good1`, `good2`, `good3`): some full triple of the stage's restrictions has a
prepared world (`UsableAll`). A triple with a prepared world passes every guard of its restrictions
(`hbad1`, `hbad2`, `hbad3`), and on any such completion every user's path is off the stage registry
(`pathOff_stage1`, `pathOff_stage2`, `pathOff_stage3`, from `pathOff_gReg`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView Paths FixedTrial SkeletonMixed Spec Private StaticWave
  StaticWave.Triple
open _root_.Quantum _root_.Quantum.Sponge

/-! ## The stage registries -/

section regs

variable [Params] {n : ℕ} (M : Fin n → Mat) (y : Fin n → Round → X) (π : Equiv.Perm (X × Z))

/-- Stage I: the trial rates of all users. -/
noncomputable abbrev stageR₁ : Finset X := gRates M y

/-- The `k` table of a table on the rates. -/
noncomputable def kOfJ (a : ↥(stageR₁ M y) → Z) : X → Z := Sector.extendFn (stageR₁ M y) a

/-- Stage II: the trial middle rates of all users in the `k` sector `a`. -/
noncomputable def stageR₂ (a : ↥(stageR₁ M y) → Z) : Finset X := gXis M y π (kOfJ M y a)

/-- The `k'` table of a table on the middle rates. -/
noncomputable def kOf'J (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) : X → Z :=
  Sector.extendFn (stageR₂ M y π a) b

/-- Stage III: the trial caps of all users in the `(k, k')` sector `(a, b)`. -/
noncomputable def stageR₃ (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) : Finset Z :=
  gCaps M y π (kOfJ M y a) (kOf'J M y π a b)

/-- **(I)** `k` at the rates. -/
noncomputable abbrev stageB1 : Registry X Z := (∅, stageR₁ M y, ∅)

/-- **(II)** `k'` at the middle rates of `a`. -/
noncomputable abbrev stageB2 (a : ↥(stageR₁ M y) → Z) : Registry X Z := (∅, ∅, stageR₂ M y π a)

/-- **(III)** `h` at the caps of `(a, b)`. -/
noncomputable abbrev stageB3 (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) :
    Registry X Z := (stageR₃ M y π a b, ∅, ∅)

/-- The three stage registries together. -/
noncomputable abbrev stageAll (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) :
    Registry X Z := (stageR₃ M y π a b, stageR₁ M y, stageR₂ M y π a)

/-- The full triples of the three stages: only their values on the stage registry matter. -/
noncomputable def stageTri1 (a : ↥(stageR₁ M y) → Z) : (Z → X) × (X → Z) × (X → Z) :=
  (0, kOfJ M y a, 0)

noncomputable def stageTri2 (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) :
    (Z → X) × (X → Z) × (X → Z) :=
  (0, 0, kOf'J M y π a b)

noncomputable def stageTri3 (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z)
    (c : ↥(stageR₃ M y π a b) → X) : (Z → X) × (X → Z) × (X → Z) :=
  (Sector.extendFn (stageR₃ M y π a b) c, 0, 0)

variable {M y π}

theorem kOfJ_aRes (k : X → Z) {x : X} (hx : x ∈ stageR₁ M y) :
    kOfJ M y (aRes (stageR₁ M y) k) x = k x :=
  Sector.extendFn_of_mem _ hx

theorem stageR₂_aRes (k : X → Z) : stageR₂ M y π (aRes (stageR₁ M y) k) = gXis M y π k :=
  gXis_congr π fun _ hx ↦ kOfJ_aRes k hx

theorem kOf'J_bRes (k k' : X → Z) {x : X} (hx : x ∈ stageR₂ M y π (aRes (stageR₁ M y) k)) :
    kOf'J M y π (aRes (stageR₁ M y) k)
      (bRes (stageR₁ M y) (stageR₂ M y π) (aRes (stageR₁ M y) k) k') x = k' x :=
  Sector.extendFn_of_mem _ hx

theorem stageR₃_bRes (k k' : X → Z) :
    stageR₃ M y π (aRes (stageR₁ M y) k)
      (bRes (stageR₁ M y) (stageR₂ M y π) (aRes (stageR₁ M y) k) k') = gCaps M y π k k' :=
  gCaps_congr π (fun _ hx ↦ kOfJ_aRes k hx) fun x hx ↦
    kOf'J_bRes k k' (by rw [stageR₂_aRes]; exact hx)

/-- **The three stage registries at the restrictions of `t` make up `gReg t`.** -/
theorem stageAll_res (h : Z → X) (k k' : X → Z) :
    stageAll M y π (aRes (stageR₁ M y) k)
      (bRes (stageR₁ M y) (stageR₂ M y π) (aRes (stageR₁ M y) k) k') = gReg M y π (h, k, k') := by
  simp only [stageAll, gReg, stageR₃_bRes, stageR₂_aRes]

/-! ## The composed cut -/

/-- Sectors depend only on the values on the registry. -/
theorem secSet3_congr (S : Type) {B : Registry X Z} {t t' : (Z → X) × (X → Z) × (X → Z)}
    (h1 : ∀ z ∈ B.1, t.1 z = t'.1 z) (h2 : ∀ x ∈ B.2.1, t.2.1 x = t'.2.1 x)
    (h3 : ∀ x ∈ B.2.2, t.2.2 x = t'.2.2 x) : secSet3 S B t = secSet3 S B t' := by
  ext s
  simp only [secSet3, SecEvent3, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨fun z hz ↦ (a1 z hz).trans (by rw [h1 z hz]),
    fun x hx ↦ (a2 x hx).trans (by rw [h2 x hx]), fun x hx ↦ (a3 x hx).trans (by rw [h3 x hx])⟩,
    fun ⟨a1, a2, a3⟩ ↦ ⟨fun z hz ↦ (a1 z hz).trans (by rw [h1 z hz]),
    fun x hx ↦ (a2 x hx).trans (by rw [h2 x hx]), fun x hx ↦ (a3 x hx).trans (by rw [h3 x hx])⟩⟩

variable {S : Type} [Fintype S] [DecidableEq S] {C : QReg}

/-- **The three cuts compose to the sector of the combined registry.** -/
theorem cut_stages (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z)
    (ta tb tc : (Z → X) × (X → Z) × (X → Z)) (ρ : SubState (C × HwReg X Z S)) :
    Sector.ecut (secSet3 S (stageB3 M y π a b) tc)
      (Sector.ecut (secSet3 S (stageB2 M y π a) tb) (Sector.ecut (secSet3 S (stageB1 M y) ta) ρ)) =
    Sector.ecut (secSet3 S (stageAll M y π a b) (tc.1, ta.2.1, tb.2.2)) ρ := by
  rw [FixedSplit.ecut_ecut (secSet3 _ (stageB2 M y π a) tb) (secSet3 _ (stageB1 M y) ta)
      {s | s ∈ secSet3 S (stageB2 M y π a) tb ∧ s ∈ secSet3 S (stageB1 M y) ta}
      fun _ ↦ Iff.rfl,
    FixedSplit.ecut_ecut (secSet3 _ (stageB3 M y π a b) tc)
      {s | s ∈ secSet3 S (stageB2 M y π a) tb ∧ s ∈ secSet3 S (stageB1 M y) ta}
      (secSet3 _ (stageAll M y π a b) (tc.1, ta.2.1, tb.2.2)) fun s ↦ ?_]
  simp only [secSet3, SecEvent3, Set.mem_ofPred_eq, notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, and_true]
  exact ⟨fun ⟨h₁, h₃, h₂⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, h₂⟩⟩

/-- **At the restrictions of `t = (h, k, k')` the stage cuts compose to the sector of `gReg t`
at `t`.** -/
theorem cut_stages_res (h : Z → X) (k k' : X → Z) (ρ : SubState (C × HwReg X Z S)) :
    let a := aRes (stageR₁ M y) k
    let b := bRes (stageR₁ M y) (stageR₂ M y π) a k'
    Sector.ecut (secSet3 S (stageB3 M y π a b)
        (stageTri3 M y π a b (cRes (stageR₁ M y) (stageR₂ M y π) (stageR₃ M y π) a b h)))
      (Sector.ecut (secSet3 S (stageB2 M y π a) (stageTri2 M y π a b))
        (Sector.ecut (secSet3 S (stageB1 M y) (stageTri1 M y a)) ρ)) =
    Sector.ecut (secSet3 S (gReg M y π (h, k, k')) (h, k, k')) ρ := by
  intro a b
  rw [cut_stages]
  have e : secSet3 S (stageAll M y π a b)
      ((stageTri3 M y π a b (cRes (stageR₁ M y) (stageR₂ M y π) (stageR₃ M y π) a b h)).1,
        (stageTri1 M y a).2.1, (stageTri2 M y π a b).2.2) =
      secSet3 S (gReg M y π (h, k, k')) (h, k, k') := by
    rw [stageAll_res h k k']
    refine secSet3_congr S (fun z hz ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hz' : z ∈ stageR₃ M y π a b := by rw [stageR₃_bRes]; exact hz
      exact Sector.extendFn_of_mem _ hz'
    · exact kOfJ_aRes k hx
    · exact kOf'J_bRes k k' (by rw [stageR₂_aRes]; exact hx)
  simp only [e]

/-- **The same composition for cuts at extended tables on the stage registries** (the form
`Sector.ecut (secSet3 S B (extend3 B tab))` of the registry partitions); the components on the
empty registries are arbitrary. -/
theorem cut_stages_extend (h : Z → X) (k k' : X → Z) (ρ : SubState (C × HwReg X Z S))
    (c₁ : ↥(∅ : Finset Z) → X) (c₃ : ↥(∅ : Finset X) → Z) (d₁ : ↥(∅ : Finset Z) → X)
    (d₂ : ↥(∅ : Finset X) → Z) (e₂ : ↥(∅ : Finset X) → Z) (e₃ : ↥(∅ : Finset X) → Z) :
    let a := aRes (stageR₁ M y) k
    let b := bRes (stageR₁ M y) (stageR₂ M y π) a k'
    Sector.ecut (secSet3 S (stageB3 M y π a b) (FixedSplit.extend3 (stageB3 M y π a b)
        (cRes (stageR₁ M y) (stageR₂ M y π) (stageR₃ M y π) a b h, e₂, e₃)))
      (Sector.ecut (secSet3 S (stageB2 M y π a) (FixedSplit.extend3 (stageB2 M y π a) (d₁, d₂, b)))
        (Sector.ecut (secSet3 S (stageB1 M y) (FixedSplit.extend3 (stageB1 M y) (c₁, a, c₃))) ρ)) =
    Sector.ecut (secSet3 S (gReg M y π (h, k, k')) (h, k, k')) ρ := by
  intro a b
  have e1 : secSet3 S (stageB1 M y) (FixedSplit.extend3 (stageB1 M y) (c₁, a, c₃)) =
      secSet3 S (stageB1 M y) (stageTri1 M y a) :=
    secSet3_congr S (fun _ hz ↦ absurd hz (notMem_empty _)) (fun _ _ ↦ rfl)
      fun _ hx ↦ absurd hx (notMem_empty _)
  have e2 : secSet3 S (stageB2 M y π a) (FixedSplit.extend3 (stageB2 M y π a) (d₁, d₂, b)) =
      secSet3 S (stageB2 M y π a) (stageTri2 M y π a b) :=
    secSet3_congr S (fun _ hz ↦ absurd hz (notMem_empty _))
      (fun _ hx ↦ absurd hx (notMem_empty _)) fun _ _ ↦ rfl
  have e3 : secSet3 S (stageB3 M y π a b) (FixedSplit.extend3 (stageB3 M y π a b)
        (cRes (stageR₁ M y) (stageR₂ M y π) (stageR₃ M y π) a b h, e₂, e₃)) =
      secSet3 S (stageB3 M y π a b)
        (stageTri3 M y π a b (cRes (stageR₁ M y) (stageR₂ M y π) (stageR₃ M y π) a b h)) :=
    secSet3_congr S (fun _ _ ↦ rfl) (fun _ hx ↦ absurd hx (notMem_empty _))
      fun _ hx ↦ absurd hx (notMem_empty _)
  simp only [e1, e2, e3]
  exact cut_stages_res h k k' ρ

end regs

/-! ## Every user's path is off the global registry of a prepared world -/

section path

variable [Params] {n : ℕ} {M : Fin n → Mat} {y : Fin n → Round → X} {π : Equiv.Perm (X × Z)}
  {f : JointKey} {k k' : X → Z}

/-- **On the joint skeleton every user's path is off the global registry.** -/
theorem pathOff_gReg (h : Z → X) (hg : GoodF M y π f k k') (i : Fin n) :
    FixedSplit.PathOff (gReg M y π (h, k, k')) (M i) π (y i) f := by
  intro r
  refine ⟨fun hz ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨iq, hiq, e⟩ := mem_image.1 hz
    exact not_hHitJ_of_goodF hg ⟨iq.1, iq.2, mem_gTrials.1 hiq, (i, r), e⟩
  · obtain ⟨iq, hiq, e⟩ := mem_image.1 hx
    exact not_kHitJ_of_goodF hg ⟨iq, hiq, (i, r), e.symm⟩
  · obtain ⟨iq, hiq, e⟩ := mem_image.1 hx
    exact not_k'HitJ_of_goodF hg ⟨iq.1, iq.2, mem_gTrials.1 hiq, (i, r), e⟩

theorem pathOff_mono {B B' : Registry X Z} {mat : Mat} {f : JointKey} {y₀ : Round → X}
    (h1 : B.1 ⊆ B'.1) (h2 : B.2.1 ⊆ B'.2.1) (h3 : B.2.2 ⊆ B'.2.2)
    (h : FixedSplit.PathOff B' mat π y₀ f) : FixedSplit.PathOff B mat π y₀ f := fun r ↦
  ⟨fun hz ↦ (h r).1 (h1 hz), fun hx ↦ (h r).2.1 (h2 hx), fun hx ↦ (h r).2.2 (h3 hx)⟩

end path

/-! ## The stage guards of the prepared worlds -/

section guards

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey)

/-- **Guard I**: some full triple has a prepared world. -/
def good1 : Prop := ∃ k k' h, UsableAll π p A T y f (h, k, k')

/-- **Guard II**: some full triple with `k = a` on the rates has a prepared world. -/
def good2 (a : ↥(@stageR₁ p.params n (mats p A T) y) → Z) : Prop :=
  ∃ k k' h, UsableAll π p A T y f (h, k, k') ∧
    ∀ x (hx : x ∈ @stageR₁ p.params n (mats p A T) y), k x = a ⟨x, hx⟩

/-- **Guard III**: some full triple with `k = a` on the rates and `k' = b` on the middle rates of
`a` has a prepared world. -/
def good3 (a : ↥(@stageR₁ p.params n (mats p A T) y) → Z)
    (b : ↥(@stageR₂ p.params n (mats p A T) y π a) → Z) : Prop :=
  ∃ k k' h, UsableAll π p A T y f (h, k, k') ∧
    (∀ x (hx : x ∈ @stageR₁ p.params n (mats p A T) y), k x = a ⟨x, hx⟩) ∧
    ∀ x (hx : x ∈ @stageR₂ p.params n (mats p A T) y π a), k' x = b ⟨x, hx⟩

variable {π p A T y f}

/-- A prepared world passes guard I. -/
theorem hbad1 : ¬good1 π p A T y f → ∀ k k' h, ¬UsableAll π p A T y f (h, k, k') :=
  fun hn k k' h hu ↦ hn ⟨k, k', h, hu⟩

/-- A prepared world passes guard II at its restriction. -/
theorem hbad2 (k : X → Z) :
    ¬good2 π p A T y f (aRes (@stageR₁ p.params n (mats p A T) y) k) →
      ∀ k' h, ¬UsableAll π p A T y f (h, k, k') :=
  fun hn k' h hu ↦ hn ⟨k, k', h, hu, fun _ _ ↦ rfl⟩

/-- A prepared world passes guard III at its restrictions. -/
theorem hbad3 (k k' : X → Z) :
    ¬good3 π p A T y f (aRes (@stageR₁ p.params n (mats p A T) y) k)
      (bRes (@stageR₁ p.params n (mats p A T) y) (@stageR₂ p.params n (mats p A T) y π)
        (aRes (@stageR₁ p.params n (mats p A T) y) k) k') →
      ∀ h, ¬UsableAll π p A T y f (h, k, k') :=
  fun hn h hu ↦ hn ⟨k, k', h, hu, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Guard I gives every user's path off stage I.** -/
theorem pathOff_stage1 (hg : good1 π p A T y f) (i : Fin n) :
    letI := p.params
    FixedSplit.PathOff (stageB1 (mats p A T) y) (mats p A T i) π (y i) f := by
  let _ := p.params
  obtain ⟨k, k', h, hu⟩ := hg
  exact pathOff_mono (B' := gReg (mats p A T) y π (h, k, k')) (fun _ hz ↦ absurd hz (notMem_empty _)) subset_rfl
    (fun _ hx ↦ absurd hx (notMem_empty _)) (pathOff_gReg h hu.forest i)

/-- **Guard II gives every user's path off stage II.** -/
theorem pathOff_stage2 {a : ↥(@stageR₁ p.params n (mats p A T) y) → Z}
    (hg : good2 π p A T y f a) (i : Fin n) :
    letI := p.params
    FixedSplit.PathOff (stageB2 (mats p A T) y π a) (mats p A T i) π (y i) f := by
  let _ := p.params
  obtain ⟨k, k', h, hu, hk⟩ := hg
  have e : stageR₂ (mats p A T) y π a = gXis (mats p A T) y π k :=
    gXis_congr π fun x hx ↦ (Sector.extendFn_of_mem a hx).trans (hk x hx).symm
  refine pathOff_mono (B' := gReg (mats p A T) y π (h, k, k')) (fun _ hz ↦ absurd hz (notMem_empty _))
    (fun _ hx ↦ absurd hx (notMem_empty _)) ?_ (pathOff_gReg h hu.forest i)
  intro x hx
  change x ∈ stageR₂ (mats p A T) y π a at hx
  rw [e] at hx
  exact hx

/-- **Guard III gives every user's path off stage III.** -/
theorem pathOff_stage3 {a : ↥(@stageR₁ p.params n (mats p A T) y) → Z}
    {b : ↥(@stageR₂ p.params n (mats p A T) y π a) → Z} (hg : good3 π p A T y f a b) (i : Fin n) :
    letI := p.params
    FixedSplit.PathOff (stageB3 (mats p A T) y π a b) (mats p A T i) π (y i) f := by
  let _ := p.params
  obtain ⟨k, k', h, hu, hk, hk'⟩ := hg
  have hka : ∀ x ∈ gRates (mats p A T) y, kOfJ (mats p A T) y a x = k x :=
    fun x hx ↦ (Sector.extendFn_of_mem a hx).trans (hk x hx).symm
  have e2 : stageR₂ (mats p A T) y π a = gXis (mats p A T) y π k := gXis_congr π hka
  have e : stageR₃ (mats p A T) y π a b = gCaps (mats p A T) y π k k' :=
    gCaps_congr π hka fun x hx ↦ by
      have hx' : x ∈ stageR₂ (mats p A T) y π a := by rw [e2]; exact hx
      exact (Sector.extendFn_of_mem b hx').trans (hk' x hx').symm
  refine pathOff_mono (B' := gReg (mats p A T) y π (h, k, k')) ?_ (fun _ hx ↦ absurd hx (notMem_empty _))
    (fun _ hx ↦ absurd hx (notMem_empty _)) (pathOff_gReg h hu.forest i)
  intro z hz
  change z ∈ stageR₃ (mats p A T) y π a b at hz
  rw [e] at hz
  exact hz

end guards

end leanSphincs.QuantumGame.Multi.Qrpm
