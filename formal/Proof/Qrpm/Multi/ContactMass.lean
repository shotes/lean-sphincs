module

public import Proof.Qrpm.Assembly.ShadowContactGame
public import Proof.Qrpm.Multi.Sources

@[expose] public section

/-!
# Direct contact with the hidden structural rows of all users

`ShadowContact.Contact` at absent sets `H, K, K'` is the event that a live database holds a cell
at a hidden key not yet hardwired. For any program with a support witness and independent sources
of weight `κ` (`contact_sources`), at most `W` sponge calls and `r` reads on every path,

  `E w(Contact) ≤ (W + r) κ`,

by the deterministic step bound of `ShadowContact` (linear in the hidden masses) and the same
uncut scalar masses as the grouped hybrid. No union over users: the sources are global.

At the global absent sets of `Sources` (`contactSetₙ`), outside contact on an enabled world the
live databases are free on the rows of the full structural union `allMasksₙ`
(`noContact_of_not_mem_contactSetₙ`), the hypothesis of the shadow transfer.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker Classical

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open _root_.leanSphincs.QuantumGame.StaticWave (Support.observe)


section generic

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type}

/-- **The contact weight from independent hidden sources**: at most `(W + r) κ` on average, for a
program with at most `W` sponge calls and `r` reads on every path, the verifier included. -/
theorem contact_sources (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
    (src : Qrpm.Mass.Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ) {W r : ℕ}
    (hW : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
      if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) W)
    (hr : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
      if Qrom.Mass.readPort (X := X) (Z := Z) (S := S) (M' := M) i then 1 else 0) r) :
    uavg (fun v ↦ (runtimeR m₀).eventWeight .instruments
      (hwProjector (Qrpm.ShadowContact.Contact (M := Finset S × M) (H v) (K v) (K' v)))
      (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤
      ((W : ℝ≥0∞) + r) * κ := by
  have h1 := Qrpm.ShadowContact.contact_mass_bound m₀ y hy inv hs H K K' κ src
    (Qrpm.Mass.SpongeQ X Z S M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h) (n := W)
    (fun v ↦ by rw [← Qrpm.Mass.spongeCharge_eq]; exact hW v)
  have h2 := Qrpm.ShadowContact.contact_mass_bound m₀ y hy inv hs H K K' κ src
    (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h) hr
  have hp : ∀ v, (runtimeR m₀).eventWeight .instruments
      (hwProjector (Qrpm.ShadowContact.Contact (M := Finset S × M) (H v) (K v) (K' v)))
      (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) ≤
      (runtimeR m₀).totalWeight .instruments (portMass (Qrpm.Mass.SpongeQ X Z S M) (H v) (K v)
          (K' v)) (realizeT v y)
          ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) +
        (runtimeR m₀).totalWeight .instruments
          (portMass (fun i ↦ Qrom.Mass.readPort (X := X) (Z := Z) (S := S) (M' := M) i = true)
            (H v) (K v) (K' v)) (realizeT v y)
          ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
    intro v
    refine (Qrpm.ShadowContact.eventWeight_contact_runtimeR_le (H v) (K v) (K' v) .instruments m₀
      (realizeT v y) (SubState.basis ())).trans ?_
    refine le_trans ?_ (totalWeight_add_weight _ _ _ _ _ _).le
    exact totalWeight_le_totalWeight _ _
      (fun i σ _ ↦ Qrpm.ShadowContact.diagMass_extHidSet_le _ _ _ i σ) _
      ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef
  refine (uavg_mono hp).trans ?_
  rw [uavg_add, add_mul]
  exact add_le_add h1 h2

end generic

/-! ## The global contact event -/

section global

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumBridge

variable (π : Equiv.Perm (X × Z)) (p : Spec.Profile) {n : ℕ} (A : Fin n → Private.Word)
  {M : Type}

/-- **Global contact** in the world `w`: a live cell at a key of the structural union of all users
not yet hardwired, on an enabled world. -/
def contactSetₙ (w : @World p.params n) : Set (HwReg X Z (Finset (@Coord p.params n) × M)) :=
  Qrpm.ShadowContact.Contact (absentHₙ π p A w) (absentKₙ π p A w) (absentK'ₙ π p A w)

/-- On an enabled world, outside global contact the live databases are free on every hidden row
of the structural union of all users. -/
theorem noContact_of_not_mem_contactSetₙ {w : @World p.params n} (he : enabledₙ π p A w)
    {s : HwReg X Z (Finset (@Coord p.params n) × M)} (hs : s ∉ contactSetₙ π p A w) :
    Qrpm.Shadow.NoContact (allMasksₙ π p A w) s.2.1 s.1 := by
  refine Qrpm.ShadowContact.noContact_of_not_mem_contact ?_ hs
  exact ⟨fun _ h ↦ ⟨he, h⟩,
    fun _ h ↦ ⟨he, h⟩,
    fun _ h ↦ ⟨he, h⟩⟩

end global

end leanSphincs.QuantumGame.Multi.Qrpm

end
