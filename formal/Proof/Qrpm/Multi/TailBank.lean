module

public import Proof.Qrpm.Multi.Tail
public import Proof.Qrpm.Multi.RequestFactor
public import Proof.Qrpm.Multi.BookBase
public import Proof.Qrpm.Multi.PreparedHardware
public import Proof.Qrpm.Multi.SkeletonStart

@[expose] public section

/-!
# The tail of a request does not raise the joint bank

After the digest scan of a request of user `u` at the transcript `tr`, the joint machine runs the
lifted tail `contRₙ`. At its single response it moves the erased label by `u`'s scalar move
(`Pages.tail_mass_eq`), which only stamps database cells away. The joint short event reads the
union of a frozen register covering the global registry, so it ignores the erased cells and is
upward closed in the databases: its mass, at every journal vector and every completion, does not
rise.

* `CoversReg`, `startHwJ_coversReg`: a frozen register holding every cell of a registry; the
  initial hardwire of the whole forest covers the global registry.
* `mem_bookBad7ₙ_eraseB`, `mem_bookBad7ₙ_within`: the joint event ignores the erased cells and is
  upward closed in the databases.
* `tail_evₙ_le`: **the bank event does not rise through the tail**, for every covering register.
* `tail_bank_leₙ`: **the forecast bank does not rise through the tail**, at the initial hardwire.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  QuantumBridge Security _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy
  GraphRuntime.Staged DeployTrial
open _root_.Quantum.Sponge hiding dw
open scoped Classical ENNReal

/-! ## Registries covered by the frozen register -/

section cover

/-- **The frozen register `F` holds every cell of the registry `B`**, in all three channels. -/
def CoversReg (F : Hw X Z) (B : Triple.Registry X Z) : Prop :=
  (∀ z ∈ B.1, F.1 z ≠ none) ∧ (∀ x ∈ B.2.1, F.2.1 x ≠ none) ∧ ∀ x ∈ B.2.2, F.2.2 x ≠ none

/-- **The initial hardwire of the whole forest covers the global registry.** -/
theorem startHwJ_coversReg (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
    (y : Fin n → @Round p.params → X) (π : Equiv.Perm (X × Z)) (f : JointKey)
    (t : SpongeKeys X Z) :
    letI := p.params
    CoversReg (startHwJ (mats p A T) y π f t) (gReg (mats p A T) y π t) := by
  let _ := p.params
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [startHwJ, hwView, gStatic,
      ite_eq_left (show z ∈ gCaps (mats p A T) y π t.2.1 t.2.2 from hz)]
    cases (frozenJ (mats p A T) π y f).1 z <;> simp
  · simp only [startHwJ, hwView, gStatic, ite_eq_left (show x ∈ gRates (mats p A T) y from hx)]
    cases (frozenJ (mats p A T) π y f).2.1 x <;> simp
  · simp only [startHwJ, hwView, gStatic,
      ite_eq_left (show x ∈ gXis (mats p A T) y π t.2.1 from hx)]
    cases (frozenJ (mats p A T) π y f).2.2 x <;> simp

end cover

/-! ## The joint event against erasure and stamping -/

section event

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X} {F : Hw X Z}
  {t : SpongeKeys X Z}

/-- **The joint event ignores the erased cells** of a registry covered by the frozen register,
whatever the hardwired cells and memory. -/
theorem mem_bookBad7ₙ_eraseB {B : Triple.Registry X Z} (hF : CoversReg F B)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (s : StoreJ p n M) (W : Hw X Z) (m : Finset (@Coord p.params n) × (Fin n → M)) :
    ((eraseB B (dw s)).1, W, m) ∈
        bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d ↔
      s ∈ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d := by
  obtain ⟨D, W', m'⟩ := s
  refine mem_liveHit7_congr_masked (fun z hz ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact ite_eq_right_iff.2 fun h ↦ (hF.1 z h hz).elim
  · exact ite_eq_right_iff.2 fun h ↦ (hF.2.1 x h hx).elim
  · exact ite_eq_right_iff.2 fun h ↦ (hF.2.2 x h hx).elim

/-- **The joint event is upward closed in the databases**, whatever the hardwired cells and
memories. -/
theorem mem_bookBad7ₙ_within {D D' : DbReg X Z} (h : Within D D') {W W' : Hw X Z}
    {m m' : Finset (@Coord p.params n) × (Fin n → M)} (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hs : (D, W, m) ∈ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d) :
    (D', W', m') ∈ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d :=
  mem_liveHit7_iff.2 (HitBad7.mono (Event.extendsAll_union F h.1 h.2.1 h.2.2)
    (mem_liveHit7_iff.1 hs))

end event

/-! ## The bank through the tail -/

section tail

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {w : @World p.params n} {us : Req → Mark M} {m₀ : Fin n → M} {u : Fin n}
  {m : Req} {t : SpongeKeys X Z} {D : QReg}

/-- **The bank event does not rise through the tail** of a request, at its response, for every
frozen register covering the global registry, every journal vector and every completion. -/
theorem tail_evₙ_le
    (hU : letI := p.params; UsableAll π p A (table w) (ys w) (fs w) t) {F : Hw X Z}
    (hF : letI := p.params; CoversReg F (gReg (mats p A (table w)) (ys w) π t))
    (tr : List (Base × HashOutput)) (ρ : SubState (D × @Storeₙ p.params M n))
    (hρ : letI := p.params; Inv3 (gReg (mats p A (table w)) (ys w) π t) t ρ.matrix)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    evₙ π p A (table w) (ys w) F t j d
        (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post ρ
          (Pages.responseₙ π p A w t u tr)) ≤
      evₙ π p A (table w) (ys w) F t j d ρ := by
  let _ := p.params
  let B := gReg (mats p A (table w)) (ys w) π t
  let E := bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A (table w) (ys w) F t j d
  let C : Set (DbReg X Z × Hw X Z) := {c | (c.1, c.2, ((∅ : Finset (@Coord p.params n)), m₀)) ∈ E}
  let σ := ((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post ρ
    (Pages.responseₙ π p A w t u tr)
  have he : {a : D × @Storeₙ p.params M n | a.2 ∈ E} = {a | eraseB B (dw a.2) ∈ C} :=
    Set.ext fun a ↦ (mem_bookBad7ₙ_eraseB hF j d a.2 _ _).symm
  have h := Pages.tail_mass_eq (us := us) (m := m) (m₀ := m₀) hU.capJ_injective
    (reg_le_gReg p A (table w) (ys w) π t u) tr ρ.matrix ρ.posSemidef hρ C
  have h1 : evₙ π p A (table w) (ys w) F t j d σ =
      diagMass {a : D × @Storeₙ p.params M n | a.2 ∈ E} σ.matrix :=
    mass_diag E σ
  have h2 : evₙ π p A (table w) (ys w) F t j d ρ =
      diagMass {a : D × @Storeₙ p.params M n | a.2 ∈ E} ρ.matrix :=
    mass_diag E ρ
  have h3 : diagMass {a : D × @Storeₙ p.params M n | a.2 ∈ E} σ.matrix =
      diagMass {a : D × @Storeₙ p.params M n | eraseB B (dw a.2) ∈ C} σ.matrix := by
    rw [he]
  have h4 : diagMass {a : D × @Storeₙ p.params M n |
        moveR π p (A u) (table w u) (ys w u) (fs w) t tr (eraseB B (dw a.2)) ∈ C} ρ.matrix ≤
      diagMass {a : D × @Storeₙ p.params M n | a.2 ∈ E} ρ.matrix :=
    diagMass_mono (fun a ha ↦ (mem_bookBad7ₙ_eraseB hF j d a.2 (eraseB B (dw a.2)).2
      ((∅ : Finset (@Coord p.params n)), m₀)).1
      (mem_bookBad7ₙ_within (Book.move_sub π p (A u) (table w u) (ys w u) (fs w) t tr _) j d ha)) _
  rw [h1, h2, h3]
  exact h.trans_le h4

/-- **The forecast bank does not rise through the tail** of a request, at its response: the bank
of the joint book at the initial hardwire of the whole forest, for every forecast, residual map,
journal vector and capacity. -/
theorem tail_bank_leₙ (hU : letI := p.params; UsableAll π p A (table w) (ys w) (fs w) t) {P : ℕ} {Q : Type}
    (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)
    (tr : List (Base × HashOutput)) (ρ : SubState (D × @Storeₙ p.params M n))
    (hρ : letI := p.params; Inv3 (gReg (mats p A (table w)) (ys w) π t) t ρ.matrix)
    (j : Fin n → @Journal p.params) (cap : Q → ℕ) :
    letI := p.params
    (bookₙ π p A (table w) (ys w) (fs w)
        (startHwJ (mats p A (table w)) (ys w) π (fs w) t) t
        (gReg (mats p A (table w)) (ys w) π t) P Tp res).bank j cap
        (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post ρ
          (Pages.responseₙ π p A w t u tr)) ≤
      (bookₙ π p A (table w) (ys w) (fs w)
        (startHwJ (mats p A (table w)) (ys w) π (fs w) t) t
        (gReg (mats p A (table w)) (ys w) π t) P Tp res).bank j cap ρ := by
  let _ := p.params
  exact Tapes.expect_mono fun d ↦ tail_evₙ_le hU
    (startHwJ_coversReg p A (table w) (ys w) π (fs w) t) tr ρ hρ j d

end tail

end leanSphincs.QuantumGame.Multi.Qrpm

end
