module

public import Proof.Qrom.Multi.Hardware
public import Proof.Qrom.Multi.Coordinates
public import Proof.Quantum.Multi.Lens

@[expose] public section

/-!
# The global register and the selected user's projected store

All users share one comparison register `Storeₙ n`: one compressed database, one hardwired
register, the disclosed tagged coordinates `Finset (Fin n × Coord)` and one selector memory per
user (`GMem`). The comparison runtime is `oracleₙ = runtimeR emptyₙ`.

At a basis state the **local store** of user `u` (`localStore A u s`) keeps the database, restricts
the hardwired `h` cells to the addresses owned by `u` (`ownHw`) and reads `u`'s view of the
labels (`Multi.view`). On owned addresses the union of hardwired and recorded cells is the global
one (`unionH_localStore`); off them the local hardware is empty (`localStore_hw_of_not_owner`).
The global hardware invariant gives the local `Staged.Hardware` and `Deploy.Installed`
(`hardware_localStore`, `installed_localStore`) and no hardwired trial cell of any user
(`localStore_no_trial`). The start projects to the local entry register (`localStore_init`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
  Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.Deploy

section reg

variable [Params] (n : ℕ)

/-- The global comparison machine: tagged coordinates, one selector memory per user. -/
abbrev Machineₙ := recHwSpec DigestResponse Address (Coordₙ n) (Fin n → Selector.Memory)

/-- **The global register**. -/
abbrev Storeₙ := HwReg DigestResponse Address (GMem n Coord Selector.Memory)

/-- The empty global labels: nothing disclosed, every selector memory empty. -/
noncomputable def emptyₙ : GMem n Coord Selector.Memory := (∅, fun _ ↦ Staged.empty.2)

/-- **The global comparison runtime.** -/
noncomputable def oracleₙ : QuantumRuntime (Machineₙ n) := runtimeR (emptyₙ n)

variable {n}

theorem view_emptyₙ (u : Fin n) : view u (emptyₙ n) = Staged.empty := by
  refine Prod.ext ?_ rfl
  ext c
  rw [mem_view]
  exact iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)

/-- **The local store of user `u`**: the database, the owned hardwired cells and `u`'s labels. -/
noncomputable def localStore {n : ℕ} (A : Fin n → Word) (u : Fin n) (s : Storeₙ n) : Store :=
  (s.1, ownHw A u s.2.1, view u s.2.2)

variable {A : Fin n → Word} {u : Fin n}

theorem localStore_db (s : Storeₙ n) : (localStore A u s).1 = s.1 := rfl

theorem localStore_hw (s : Storeₙ n) : (localStore A u s).2.1 = ownHw A u s.2.1 := rfl

theorem localStore_labels (s : Storeₙ n) : (localStore A u s).2.2 = view u s.2.2 := rfl

theorem dw_localStore (s : Storeₙ n) : dw (localStore A u s) = (s.1, ownHw A u s.2.1) := rfl

theorem localStore_hw_of_owner (s : Storeₙ n) {z : Address} (h : owner A z = some u) :
    (localStore A u s).2.1.1 z = s.2.1.1 z := ownHw_of_owner h

theorem localStore_hw_of_not_owner (s : Storeₙ n) {z : Address} (h : owner A z ≠ some u) :
    (localStore A u s).2.1.1 z = none := ownHw_of_not_owner h

/-- **On owned addresses the local union of hardwired and recorded cells is the global one.** -/
theorem unionH_localStore (s : Storeₙ n) {z : Address} (h : owner A z = some u) :
    unionH (localStore A u s) z = unionH s z := by
  rw [unionH_apply, unionH_apply, localStore_hw_of_owner s h]
  rfl

/-- Off the owned addresses the local union is the database. -/
theorem unionH_localStore_of_not_owner (s : Storeₙ n) {z : Address} (h : owner A z ≠ some u) :
    unionH (localStore A u s) z = s.1.1 z := by
  rw [unionH_apply, localStore_hw_of_not_owner s h]
  rfl

/-- Projecting a stamp at `u` to `u` is the local stamp of the projection. -/
theorem dw_localStore_stamp (zs : List Address) (t : Address → Option DigestResponse)
    (s s' : Storeₙ n) (h : dw s' = stamp zs t (dw s))
    (hzs : ∀ z ∈ zs, owner A z = some u) :
    dw (localStore A u s') = stamp zs t (dw (localStore A u s)) := by
  have h1 : s'.1 = (stamp zs t (dw s)).1 := congrArg Prod.fst h
  have h2 : s'.2.1 = (stamp zs t (dw s)).2 := congrArg Prod.snd h
  rw [dw_localStore, dw_localStore, h1, h2]
  refine Prod.ext rfl (Prod.ext (funext fun z ↦ ?_) rfl)
  by_cases ho : owner A z = some u
  · rw [ownHw_of_owner ho]
    by_cases hz : z ∈ zs
    · rw [stamp_hw_of_mem _ _ _ hz, stamp_hw_of_mem _ _ _ hz]
    · rw [stamp_hw_of_notMem _ _ _ hz, stamp_hw_of_notMem _ _ _ hz]
      exact (ownHw_of_owner ho).symm
  · rw [ownHw_of_not_owner ho, stamp_hw_of_notMem _ _ _ fun hz ↦ ho (hzs z hz)]
    exact (ownHw_of_not_owner ho).symm

end reg

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  {j : Fin n → @Journal p.params}

/-- **The selected user's hardware**: the local invariant of the projected store. -/
theorem hardware_localStore (hA : Function.Injective A) {s : @Storeₙ p.params n}
    (h : Hardwareₙ p A w j s.2.1) (u : Fin n) :
    Hardware p (A u) (w u) (j u) (@localStore p.params n A u s).2.1 :=
  hardware_ownHw hA h u

/-- **The selected user's installed rows** on the projected store. -/
theorem installed_localStore (hA : Function.Injective A) {s : @Storeₙ p.params n}
    (h : Hardwareₙ p A w j s.2.1) (u : Fin n) :
    Installed p (A u) (w u) (@Journal.batches p.params (j u)) (@localStore p.params n A u s) :=
  ⟨(hardware_ownHw hA h u).fits, (hardware_ownHw hA h u).on⟩

/-- No trial cell of the selected user is hardwired on the projected store. -/
theorem localStore_no_trial (hA : Function.Injective A) {s : @Storeₙ p.params n}
    (h : Hardwareₙ p A w j s.2.1) (u : Fin n) :
    ∀ z ∈ trialSet p (A u) (w u), (@localStore p.params n A u s).2.1.1 z = none := fun z hz ↦
  (ownHw_of_owner (owner_trialSet p hA u (w u) hz)).trans (hardwareₙ_no_trial hA h u z hz)

/-- **The start projects to the local entry register.** -/
theorem localStore_init (hA : Function.Injective A) (u : Fin n) {s : @Storeₙ p.params n}
    (h : s.1 = emptyDb ∧ s.2.1 = initWₙ p A w) :
    (@localStore p.params n A u s).1 = emptyDb ∧
      (@localStore p.params n A u s).2.1 = initW p (A u) (w u) := by
  let _ := p.params
  refine ⟨h.1, ?_⟩
  rw [localStore_hw, h.2, ownHw_initWₙ hA u]

end leanSphincs.QuantumGame.Multi.Shared

end
