module

public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.ShadowLedgerPrep
public import Proof.Qrpm.Assembly.PrunedBound
public import Proof.Quantum.StaticWave.TotalDB
public import Proof.Quantum.StaticWave.Carrier

@[expose] public section

/-!
# The entry state of the QRPM book

The entry state of the book is the setup state cut by the static trial sector:
`start = Sector.ecut (secSet3 _ (reg π p P T y t) t) (entry π p P T y f m₀)`.

* `start_support`: its states agree, off the registry, with a setup state: empty databases off the
  registry, hardwired cells exactly `initW`, and grade `0`.
* `start_graded`: grade at most `3 · 2^50 ≤ 2^52` (the registry cells).
* `start_bank_zero`: the shadow-ledger event has no mass (`ShadowLedger.initial_not_bad`).
* `start_fixed` (`Inv3`), `start_total` (no decompressed `⊥`), `start_reads` (`PageD []`),
  `start_saved`, `start_room` and `start_fits`: the remaining parts of `Book.Valid` at the empty
  journal, except the hardware safety (`Deploy.Safe`), which follows from `start_hw`.
-/

open Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)

/-- **The entry state of the book**: the setup state cut by the static trial sector. -/
noncomputable def start : SubState (U × Store p M) :=
  Sector.ecut (Triple.secSet3 _ (reg π p P T y t) t) (entry π p P T y f m₀)

/-! ## Support -/

/-- The setup state has grade `0`. -/
theorem entry_grade :
    letI := p.params
    QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2) (Set.Iic 0)
      (entry π p P T y f m₀ (M := M)).matrix := by
  let _ := p.params
  have h := Cut.growth_run (FullPrior.growth (hwH (material p P T) π (keys f).1 (keys f).2 y)
      (hwK (material p P T) y) (hwK' (material p P T) π (keys f).1 (keys f).2 y)
      (∅, m₀)) (setup_cost π p P T y f M)
    (ρ := (SubState.basis () : SubState U).prod (oracle p m₀).init)
    (FullPrior.supportedOn_init (hwH (material p P T) π (keys f).1 (keys f).2 y)
      (hwK (material p P T) y) (hwK' (material p P T) π (keys f).1 (keys f).2 y) (∅, m₀)
      (SubState.basis () : SubState U).matrix) ()
  exact h

/-- The setup states. -/
def setupSet : Set (Store p M) :=
  letI := p.params
  {s | s.1 = Deploy.emptyDb ∧ s.2.1 = Deploy.initW π p P T y f ∧
    grade π (material p P T) y f s ≤ 0}

theorem entry_support (hi : Function.Injective (@capAt p.params (material p P T) π y f)) :
    QuerySupportedOn Prod.snd (setupSet π p P T y f (M := M)) (entry π p P T y f m₀).matrix := by
  let _ := p.params
  have h1 := Cut.support_of_mass (q := Prod.snd) (entry π p P T y f m₀).posSemidef
    (Deploy.entry_supp π p P T y f m₀ hi)
  have h2 := entry_grade π p P T y f m₀ (M := M)
  intro a b hab
  exact ⟨⟨(h1 a b hab).1.1, (h1 a b hab).1.2, (h2 a b hab).1⟩,
    ⟨(h1 a b hab).2.1, (h1 a b hab).2.2, (h2 a b hab).2⟩⟩

/-- The states of the entry: agreeing off the registry with a setup state. -/
def startSet : Set (Store p M) :=
  {s | ∃ c ∈ setupSet π p P T y f (M := M), Triple.Agree (reg π p P T y t) s c}

theorem start_support (hi : Function.Injective (@capAt p.params (material p P T) π y f)) :
    QuerySupportedOn Prod.snd (startSet π p P T y f t (M := M))
      (start π p P T y f t m₀).matrix := by
  let _ := p.params
  refine Cut.support_conj (L := (1 : Matrix U U ℂ) ⊗ₖ
    hwDecProj (Triple.secSet3 (Finset (@Joint.Coord p.params) × M) (reg π p P T y t) t))
    (entry_support π p P T y f m₀ hi) ?_
  intro a b hab hb
  exact ⟨b.2, hb, (Triple.keepsOff_hwDecProj_on (Triple.on_secEvent3 _ t) _
    (fun _ ↦ Iff.rfl) a b hab).2⟩

/-! ## Grade -/

theorem dbGrade_le_of_off {A Y : Type} [Fintype A] [DecidableEq A] {D : Database A Y}
    {B : Finset A} (h : ∀ z ∉ B, D z = none) : Grades.dbGrade ∅ D ≤ B.card := by
  refine Finset.card_le_card fun z hz ↦ ?_
  have hz' : (D z).isSome := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
  by_contra hn
  rw [h z hn] at hz'
  exact Bool.false_ne_true hz'

/-- A state agreeing off a registry with empty databases holds at most the registry cells. -/
theorem regGrade_le {B : Triple.Registry X Z} {s c : Store p M}
    (hc : c.1 = Deploy.emptyDb) (h : Triple.Agree B s c) :
    FullPrior.regGrade s.1 ≤ B.1.card + B.2.1.card + B.2.2.card := by
  have e : ∀ {A Y : Type} (D : Database A Y) (z : A), D = Database.empty → D z = none :=
    fun D z hD ↦ by rw [hD]; rfl
  unfold FullPrior.regGrade
  refine Nat.add_le_add (Nat.add_le_add (dbGrade_le_of_off fun z hz ↦ ?_)
    (dbGrade_le_of_off fun x hx ↦ ?_)) (dbGrade_le_of_off fun x hx ↦ ?_)
  · rw [h.1 z hz]; exact e _ z (congrArg Prod.fst hc)
  · rw [h.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.1) hc)
  · rw [h.2.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.2) hc)

theorem grade_le_of_agree {B : Triple.Registry X Z} {s c : Store p M}
    (hc : c ∈ setupSet π p P T y f (M := M)) (h : Triple.Agree B s c) :
    letI := p.params
    grade π (material p P T) y f s ≤ B.1.card + B.2.1.card + B.2.2.card := by
  let _ := p.params
  have hg : grade π (material p P T) y f c ≤ 0 := hc.2.2
  change FullPrior.regGrade s.1 + FullPrior.hwGrade _ _ _ s.2.1 ≤ _
  change FullPrior.regGrade c.1 + FullPrior.hwGrade _ _ _ c.2.1 ≤ 0 at hg
  rw [show s.2.1 = c.2.1 from congrArg Prod.fst h.2.2.2]
  have := regGrade_le p hc.1 h
  omega

/-- The trial registry has at most `3 · 2^50 ≤ 2^52` cells. -/
theorem card_reg_le : letI := p.params
    (reg π p P T y t).1.card + (reg π p P T y t).2.1.card + (reg π p P T y t).2.2.card ≤ 2^52 := by
  let _ := p.params
  have ht := FixedTrial.card_trials_le (Qrom.Assembly.Commit.keyBound_profile_le p)
  rw [reg_eq π p P T y t.1 t.2.1 t.2.2]
  have h1 := (Finset.card_image_le (s := FixedTrial.trials) (f := fun q ↦
    FixedTrial.trialCap (material p P T).P (GraphView.publicData (lab (material p P T) y)) π
      t.2.1 t.2.2 q.1 q.2))
  have h2 := (Finset.card_image_le (s := FixedTrial.trials) (f := fun q ↦
    FixedTrial.trialRate (material p P T).P (GraphView.publicData (lab (material p P T) y)) q.1 q.2))
  have h3 := (Finset.card_image_le (s := FixedTrial.trials) (f := fun q ↦
    FixedTrial.trialXi (material p P T).P (GraphView.publicData (lab (material p P T) y)) π
      t.2.1 q.1 q.2))
  change (FixedTrial.trials.image _).card + (FixedTrial.trials.image _).card +
    (FixedTrial.trials.image _).card ≤ 2^52
  omega

/-- **The entry state has grade at most `2^52`.** -/
theorem start_graded (hi : Function.Injective (@capAt p.params (material p P T) π y f)) :
    Trial.Graded π p (material p P T) y f (2^52) (start π p P T y f t m₀ (M := M)) := by
  let _ := p.params
  refine (start_support π p P T y f t m₀ hi).imp (fun s ⟨c, hc, h⟩ ↦ ?_)
  exact (grade_le_of_agree π p P T y f hc h).trans (card_reg_le π p P T y t)

/-! ## The ledger event -/

/-- **The ledger event has no mass at the entry.** -/
theorem start_bank_zero (hprep : Prepared π p P T y f t) (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ) :
    Cut.predicted (fun d' ↦ bad (M := M) π p P T y f t j d') d n
      (start π p P T y f t m₀) = 0 := by
  let _ := p.params
  refine Cut.predicted_zero _ _ _ _ fun a ha v ↦ ?_
  obtain ⟨c, hc, h⟩ := ((start_support π p P T y f t m₀ hprep.cap) a a ha).1
  have e : ∀ {A Y : Type} (D : Database A Y) (z : A), D = Database.empty → D z = none :=
    fun D z hD ↦ by rw [hD]; rfl
  have hreg := reg_eq π p P T y t.1 t.2.1 t.2.2
  obtain ⟨d₁, d₂, d₃⟩ := a.2.1
  refine initial_not_bad_prepared hprep (fun z hz ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) _ _ _
  · by_contra hn
    have := h.1 z (by rw [hreg]; exact hn)
    rw [this, e _ z (congrArg Prod.fst hc.1)] at hz
    exact Bool.false_ne_true hz
  · by_contra hn
    have := h.2.1 x (by rw [hreg]; exact hn)
    rw [this, e _ x (congrArg (fun D ↦ D.2.1) hc.1)] at hx
    exact Bool.false_ne_true hx
  · by_contra hn
    have := h.2.2.1 x (by rw [hreg]; exact hn)
    rw [this, e _ x (congrArg (fun D ↦ D.2.2) hc.1)] at hx
    exact Bool.false_ne_true hx

/-! ## The invariant and the decompressed supports -/

/-- No cell of the registry is hardwired at `initW`. -/
theorem offW_initW (hprep : Prepared π p P T y f t) :
    OffW (reg π p P T y t) (Deploy.initW π p P T y f) := by
  let _ := p.params
  have he : Qrom.Assembly.Deploy.Within (hwEmpty X Z) (Deploy.full π p P T y f) :=
    ⟨fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h⟩
  exact offW_of_within_frozen π p P T y f t.1 t.2.1 t.2.2 hprep.ok.1 hprep.sep
    (Qrom.Assembly.Deploy.within_stamp3 _ _ _ he)

/-- **The entry state satisfies `Inv3`.** -/
theorem start_fixed (hprep : Prepared π p P T y f t) :
    Inv3 (reg π p P T y t) t (start π p P T y f t m₀ (M := M)).matrix := by
  let _ := p.params
  refine ⟨?_, (start_support π p P T y f t m₀ hprep.cap).imp fun s ⟨c, hc, h⟩ ↦ ?_⟩
  · change MatrixMap.conj _ (Sector.ecut _ _).matrix = (Sector.ecut _ _).matrix
    rw [Sector.ecut_matrix, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
      Sector.one_kron_hwDecProj_idem]
  · show OffW (reg π p P T y t) s.2.2.1
    rw [show s.2.2.1 = c.2.1 from congrArg Prod.fst h.2.2.2, hc.2.1]
    exact offW_initW π p P T y f t hprep

/-- **No decompressed `⊥` at the entry.** -/
theorem start_total : DSupp {s : Store p M | NoBotDb s.1} (start π p P T y f t m₀).matrix := by
  let _ := p.params
  unfold DSupp Qrom.Assembly.Trial.Supp Qrom.Assembly.Trial.dec
  rw [MatrixMap.amplifyLeft_conj]
  exact TotalDB.decNoBot_ecut _ (ρ := entry π p P T y f m₀)
    (TotalDB.runtimeR_run₂_post_decNoBot (∅, m₀) (setup π p P T y f M) ()
      (ρ := (SubState.basis () : SubState U).prod (oracle p m₀).init)
      (TotalDB.decNoBot_init (∅, m₀) (SubState.basis () : SubState U).matrix))

/-- **The empty page holds trivially.** -/
theorem start_reads : DSupp (Trial.PageD π []) (start π p P T y f t m₀ (M := M)).matrix :=
  fun _ _ _ ↦ ⟨fun _ hc ↦ absurd hc List.not_mem_nil, fun _ hc ↦ absurd hc List.not_mem_nil⟩

/-- **The hardwired cells at the entry are `initW`**, and the databases are empty off the
registry: the input of `Deploy.safeW_initW`. -/
theorem start_hw (hi : Function.Injective (@capAt p.params (material p P T) π y f)) :
    Supp {s : Store p M | s.2.1 = Deploy.initW π p P T y f ∧
      (∀ z ∉ (reg π p P T y t).1, s.1.1 z = none) ∧
      (∀ x ∉ (reg π p P T y t).2.1, s.1.2.1 x = none) ∧
      ∀ x ∉ (reg π p P T y t).2.2, s.1.2.2 x = none} (start π p P T y f t m₀).matrix := by
  let _ := p.params
  have e : ∀ {A Y : Type} (D : Database A Y) (z : A), D = Database.empty → D z = none :=
    fun D z hD ↦ by rw [hD]; rfl
  refine (start_support π p P T y f t m₀ hi).imp fun s ⟨c, hc, h⟩ ↦ ⟨?_, fun z hz ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · show s.2.2.1 = _
    rw [show s.2.2.1 = c.2.1 from congrArg Prod.fst h.2.2.2, hc.2.1]
  · rw [h.1 z hz]; exact e _ z (congrArg Prod.fst hc.1)
  · rw [h.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.1) hc.1)
  · rw [h.2.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.2) hc.1)

/-! ## The journal parts -/

theorem start_fits : letI := p.params
    Journal.Fits (valid π p P T y t) (reply p P T y) Journal.start [] (fun _ ↦ none) := by
  let _ := p.params
  exact Journal.fits_start

theorem start_saved : Saved π p P T y f (@Journal.start p.params) [] := by
  let _ := p.params
  refine ⟨⟨fun z hz ↦ absurd hz (by simp [Trial.pageReg]), fun x hx ↦ absurd hx
    (by simp [Trial.pageReg]), fun x hx ↦ absurd hx (by simp [Trial.pageReg])⟩, ?_⟩
  intro r hr
  exact absurd hr (by simp [Journal.start])

theorem room_arith (p : Profile) {q : ℕ} (hq : q ≤ 2^65) :
    2^52 + 6 * q + calls p p.limit ≤ 2^72 := by
  let _ := p.params
  have hc : calls p p.limit ≤ 2^60 := by
    cases p <;> decide
  omega

/-- **Room at the entry**: grade `2^52`, `6 q` queries for `q ≤ 2^65`, `p.limit` signatures. -/
theorem start_room (hi : Function.Injective (@capAt p.params (material p P T) π y f)) {q : ℕ}
    (hq : q ≤ 2^65) :
    RoomFor π p P T y f (6 * q) p.limit [] (start π p P T y f t m₀ (M := M)) := by
  let _ := p.params
  refine ⟨?_, 2^52, room_arith p hq, start_graded π p P T y f t m₀ hi⟩
  rw [List.length_nil, Nat.zero_add]
  cases p <;> decide

end leanSphincs.QuantumGame.Qrpm.Book

end
