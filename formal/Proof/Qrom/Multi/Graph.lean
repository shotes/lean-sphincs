module

public import Proof.Qrom.Multi.Owner

@[expose] public section

/-!
# One ranked table for all users

`Tagged.table T own` joins ranked tables `T u`, one per user, into one
`Stopped.RankedTable (Fin n × Pos) D Y` on a single residual oracle: the rank, dependencies and
sealedness of `(u, s)` are those of `s` in `T u`, and its cell is the cell of `s` in `T u` at the
restriction `restrict v u` of the values. The position inverse first reads the owner `own z`,
then the local position; this needs every local cell to be owned by its user (`hown`).

* `tab_eq`: the table of a function is the family of its local tables.
* `fill_owned`, `fill_unowned`: the global hardwiring agrees with the local hardwiring of the owner
  on an owned address, and with the residual function off all rows.
* `tableₙ p hA T`: the structural tables `Graph.Tg p (A u) (T u)` tagged by `owner A`; its
  position inverse is `pos A` (`addr_tableₙ`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Stopped Private Qrom.Graph QuantumBridge Spec _root_.Quantum.Qrom

namespace Tagged

variable {n : ℕ} {Pos D Y : Type}

/-- The values of one user. -/
def restrict (v : Fin n × Pos → Y) (u : Fin n) : Pos → Y := fun s ↦ v (u, s)

/-- The embedding of the positions of one user. -/
def tag (u : Fin n) : Pos ↪ Fin n × Pos := ⟨(u, ·), Prod.mk_right_injective u⟩

variable (T : Fin n → RankedTable Pos D Y) (own : D → Option (Fin n))
  (hown : ∀ u s v, own ((T u).cell s v) = some u)

/-- **The tagged ranked table** of the users' tables. -/
def table : RankedTable (Fin n × Pos) D Y where
  rank us := (T us.1).rank us.2
  deps us := ((T us.1).deps us.2).map (tag us.1)
  deps_rank us c hc := by
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hc
    exact (T us.1).deps_rank us.2 s' hs'
  cell us v := (T us.1).cell us.2 (restrict v us.1)
  dep us v v' h := (T us.1).dep us.2 _ _ fun s' hs' ↦ h (us.1, s') (Finset.mem_map_of_mem _ hs')
  addr z := (own z).bind fun u ↦ ((T u).addr z).map (u, ·)
  addr_cell us v := by
    rw [hown, Option.bind_some, (T us.1).addr_cell, Option.map_some]
  sealed us := (T us.1).sealed us.2

theorem cell_eq (u : Fin n) (s : Pos) (v : Fin n × Pos → Y) :
    (table T own hown).cell (u, s) v = (T u).cell s (restrict v u) := rfl

theorem mem_deps {u u' : Fin n} {s s' : Pos} :
    (u', s') ∈ (table T own hown).deps (u, s) ↔ u' = u ∧ s' ∈ (T u).deps s := by
  change (u', s') ∈ ((T u).deps s).map (tag u) ↔ _
  simp only [Finset.mem_map, tag, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, h⟩
    exact ⟨s', h, rfl, rfl⟩

theorem sealed_iff (u : Fin n) (s : Pos) :
    (table T own hown).sealed (u, s) ↔ (T u).sealed s := Iff.rfl

/-- **The global table is the family of local tables.** -/
theorem tab_eq [Zero Y] (H : D → Y) :
    (table T own hown).tab H = fun us ↦ (T us.1).tab H us.2 :=
  (table T own hown).tab_eq_of_agrees fun us ↦ ((T us.1).tab_eq H us.2).symm

theorem cell_ne_of_owner {z : D} {u : Fin n} (hz : own z = some u) {u' : Fin n} (hu : u' ≠ u)
    (s : Pos) (v : Fin n × Pos → Y) : (table T own hown).cell (u', s) v ≠ z := fun h ↦
  hu (Option.some.inj ((hown u' s _).symm.trans ((congrArg own h).trans hz)))

/-- **On an owned address the global hardwiring is that of the owner.** -/
theorem fill_owned {z : D} {u : Fin n} (hz : own z = some u) (v w : Fin n × Pos → Y)
    (H : D → Y) :
    (table T own hown).toLazy.fill v w H z =
      (T u).toLazy.fill (restrict v u) (restrict w u) H z := by
  by_cases hc : ∃ s, (T u).cell s (restrict v u) = z
  · obtain ⟨s, rfl⟩ := hc
    exact ((table T own hown).toLazy.fill_cell v w H (u, s)).trans
      ((T u).toLazy.fill_cell (restrict v u) (restrict w u) H s).symm
  · push Not at hc
    rw [(T u).toLazy.fill_of_forall_ne hc]
    refine (table T own hown).toLazy.fill_of_forall_ne fun us ↦ ?_
    by_cases hu : us.1 = u
    · obtain ⟨u', s⟩ := us
      cases hu
      exact hc s
    · exact cell_ne_of_owner T own hown hz hu us.2 v

/-- **Off all rows the global hardwiring is the residual function.** -/
theorem fill_unowned {z : D} (hz : own z = none) (v w : Fin n × Pos → Y) (H : D → Y) :
    (table T own hown).toLazy.fill v w H z = H z :=
  (table T own hown).toLazy.fill_of_forall_ne fun us h ↦ by
    have := (hown us.1 us.2 (restrict v us.1)).symm.trans ((congrArg own h).trans hz)
    cases this

end Tagged

/-! ## The structural tables of the users -/

variable (p : Profile) {n : ℕ} {A : Fin n → Word}

theorem owner_Tg (hA : Function.Injective A) (T : Fin n → Private.Table) (u : Fin n)
    (s : @Act p.params) (v : @Act p.params → DigestResponse) :
    owner A ((Tg p (A u) (T u)).cell s v) = some u := by
  let _ := p.params
  exact owner_cell hA (bytes_par p (A u) (T u)) _ _ _ s v

/-- **The global structural table**: every user's retained positions on one digest oracle. -/
noncomputable def tableₙ (hA : Function.Injective A) (T : Fin n → Private.Table) :
    RankedTable (Fin n × @Act p.params) Address DigestResponse :=
  Tagged.table (fun u ↦ Tg p (A u) (T u)) (owner A) (owner_Tg p hA T)

theorem cell_tableₙ (hA : Function.Injective A) (T : Fin n → Private.Table) (u : Fin n)
    (s : @Act p.params) (v : Fin n × @Act p.params → DigestResponse) :
    (tableₙ p hA T).cell (u, s) v = (Tg p (A u) (T u)).cell s (Tagged.restrict v u) := rfl

/-- The position inverse of the global table is the tagged position `pos A`. -/
theorem addr_tableₙ (hA : Function.Injective A) (T : Fin n → Private.Table) :
    (tableₙ p hA T).addr = @pos n p.params A := by
  funext z
  let _ := p.params
  change (owner A z).bind (fun u ↦ ((Tg p (A u) (T u)).addr z).map (u, ·)) = pos A z
  rfl

end leanSphincs.QuantumGame.Multi.Shared

end
