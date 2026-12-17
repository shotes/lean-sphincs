module

public import Proof.Qrpm.Multi.Paths

@[expose] public section

/-!
# Freezing the forest of all users (multi-user QRPM)

Fix `π` and the coordinates `y : Fin n → Round → X` of all users. One joint key
`f : JointKey = X ⊕ X → Z` carries the shared structural masks `(k₀, k₀') = keys f`. The visited
rows of **all** users (`portsJ`: the `k` rows at every user's structural entering rates, the `k'`
rows at every user's round rates) are exposed once (`rowsJ`); with the `h` cells of every user's
rounds installed this is one hardware `frozenJ`, not `n` independent overwrites.

* `stopped_keysJ`: every visited key address is determined by previous answers, also across users
  (shared `k` addresses are allowed); the scalar `Paths.stopped_keys` per user.
* `freeze_lawJ`: on the joint cap-injectivity indicator, re-sampling all three functions while
  retaining exactly the visited rows is the joint masked fill. The indicator is kept through the
  equality.
* `ow_kJ`, `ow_k'J`, `ow_hJ`: off the frozen cells the actual functions are the fresh ones.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security Paths Stopped
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat) (π : Equiv.Perm (X × Z)) (y : Fin n → Round → X)

/-- The state after `π` of a structural round of some user. -/
def midJ (f : JointKey) (u : Fin n × Round) : X × Z := midAt (M u.1) π (y u.1) f u.2

/-- The `h` cell of a structural round of some user. -/
def capJ (f : JointKey) (u : Fin n × Round) : Z := capAt (M u.1) π (y u.1) f u.2

/-- The visited key addresses of all users. -/
noncomputable def portsJ (f : JointKey) : List (X ⊕ X) :=
  let us := (Finset.univ : Finset (Fin n × Round)).toList
  us.map (fun u ↦ .inl (xpJ M y u)) ++ us.map (fun u ↦ .inr (midJ M π y f u).1)

/-- The visited rows of all users. -/
noncomputable def rowsJ (f : JointKey) := expose (portsJ M π y f) f

theorem mem_portsJ (f : JointKey) (i : Fin n) {x : X ⊕ X} (hx : x ∈ ports (M i) π (y i) f) :
    x ∈ portsJ M π y f := by
  simp only [ports, portsJ, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and] at hx ⊢
  rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact .inl ⟨(i, r), rfl⟩
  · exact .inr ⟨(i, r), rfl⟩

/-- **Stopping for all users at once.** -/
theorem stopped_keysJ (f g : JointKey) (h : ∀ p ∈ rowsJ M π y f, g p.1 = p.2) :
    midJ M π y g = midJ M π y f ∧ capJ M π y g = capJ M π y f ∧ rowsJ M π y g = rowsJ M π y f := by
  have he (x) (hx : x ∈ portsJ M π y f) : g x = f x :=
    h (x, f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have one (i : Fin n) := stopped_keys (M i) π (y i) f g fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact he x (mem_portsJ M π y f i hx)
  have hm : midJ M π y g = midJ M π y f := funext fun u ↦ congrFun (one u.1).1 u.2
  have hc : capJ M π y g = capJ M π y f := funext fun u ↦ congrFun (one u.1).2.1 u.2
  refine ⟨hm, hc, ?_⟩
  have hp : portsJ M π y g = portsJ M π y f := by unfold portsJ; rw [hm]
  rw [rowsJ, hp]
  exact expose_congr h

/-- The programmed joint key agrees with `f` on the exposed rows. -/
theorem program_rowsJ (f u : JointKey) :
    ∀ q ∈ rowsJ M π y f, program (rowsJ M π y f) u q.1 = q.2 := fun q hq ↦
  (program_of_mem (g := f) (fun r hr ↦ (expose_graph _ f r hr).symm)
    (List.mem_map_of_mem hq) u).trans (expose_graph _ f q hq)

/-- **The hardware of the whole forest**: the `h` cells of all users' rounds installed, the
visited `k` and `k'` rows stored. -/
noncomputable def frozenJ (f : JointKey) : Hw X Z :=
  (installed (capJ M π y f) (fun u ↦ y u.1 u.2 - (midJ M π y f u).1),
    fun x ↦ stored (rowsJ M π y f) (.inl x), fun x ↦ stored (rowsJ M π y f) (.inr x))

theorem capJ_eq_cell (f : JointKey) (u : Fin n × Round) :
    capJ M π y f u = (tableJ M π (keys f).1 (keys f).2).cell u (Function.uncurry y) := rfl

/-- The joint cap-injectivity indicator is the joint mask. -/
theorem capJ_inj_iff (f : JointKey) :
    Function.Injective (capJ M π y f) ↔
      (tableJ M π (keys f).1 (keys f).2).Inj (Function.uncurry y) := Iff.rfl

theorem overwrite_frozenJ (f u : JointKey) (h : Z → X) :
    overwrite (frozenJ M π y f) (h, keys u) =
      ((tableJ M π (keys f).1 (keys f).2).fillV (Function.uncurry y) h,
        keys (program (rowsJ M π y f) u)) :=
  Prod.ext (installed_fill (tableJ M π (keys f).1 (keys f).2) (Function.uncurry y) h) rfl

/-- **Re-sample all three functions for all users, retaining exactly the visited rows.** -/
theorem freeze_lawJ (F : SpongeKeys X Z → ℝ≥0∞) :
    avg (fun f : JointKey ↦ flag (Function.Injective (capJ M π y f)) *
      avg fun h ↦ F ((tableJ M π (keys f).1 (keys f).2).fillV (Function.uncurry y) h, keys f)) =
    avg fun f : JointKey ↦ flag (Function.Injective (capJ M π y f)) *
      avg fun t ↦ F (overwrite (frozenJ M π y f) t) := by
  let obs := fun f ↦ (capJ M π y f, midJ M π y f)
  let pay := fun d : (Fin n × Round → Z) × (Fin n × Round → X × Z) ↦ fun f : JointKey ↦
    flag (Function.Injective d.1) * avg fun h : Z → X ↦
      F ((fun z ↦ (installed d.1 (fun u ↦ y u.1 u.2 - (d.2 u).1) z).getD (h z)), keys f)
  have hp (f u : JointKey) : pay (obs f) u = flag (Function.Injective (capJ M π y f)) *
      avg fun h ↦ F ((tableJ M π (keys f).1 (keys f).2).fillV (Function.uncurry y) h, keys u) := by
    exact congrArg (flag (Function.Injective (capJ M π y f)) * ·) (avg_congr fun h ↦
      congrArg F (Prod.ext (installed_fill (tableJ M π (keys f).1 (keys f).2)
        (Function.uncurry y) h) rfl))
  have hh := avg_program_stopped (rowsJ M π y) obs (fun f ↦ expose_graph _ f)
    (fun f g e ↦ (stopped_keysJ M π y f g e).2.2)
    (fun f g e ↦ Prod.ext (stopped_keysJ M π y f g e).2.1 (stopped_keysJ M π y f g e).1) pay
  simp only [hp] at hh
  refine hh.trans (avg_congr fun f ↦ ?_)
  rw [avg_mul, avg_comm, avg_prod (fun t : SpongeKeys X Z ↦ F (overwrite (frozenJ M π y f) t))]
  refine congrArg (_ * ·) (avg_congr fun h ↦ ?_)
  exact (avg_congr fun u ↦ congrArg F (overwrite_frozenJ M π y f u h).symm).trans
    (avg_equiv keys (fun t ↦ F (overwrite (frozenJ M π y f) (h, t))))

/-! ## Off the frozen cells -/

variable (f : JointKey)

theorem frozenJ_k_none {x : X} (hx : ∀ u, xpJ M y u ≠ x) : (frozenJ M π y f).2.1 x = none := by
  simp only [frozenJ, stored, rowsJ, expose]
  exact FixedTrial.lookup_map_none f (by simp [portsJ, hx])

theorem frozenJ_k'_none {x : X} (hx : ∀ u, (midJ M π y f u).1 ≠ x) :
    (frozenJ M π y f).2.2 x = none := by
  simp only [frozenJ, stored, rowsJ, expose]
  exact FixedTrial.lookup_map_none f (by simp [portsJ, hx])

theorem frozenJ_h_none {z : Z} (hz : ∀ u, capJ M π y f u ≠ z) : (frozenJ M π y f).1 z = none := by
  show installed (capJ M π y f) (fun u ↦ y u.1 u.2 - (midJ M π y f u).1) z = none
  unfold installed
  split
  · rename_i h
    obtain ⟨_, hr⟩ := h
    exact absurd hr (hz _)
  · rfl

/-- Off the frozen `k` rows of all users the actual `k` is the fresh one. -/
theorem ow_kJ (t : SpongeKeys X Z) {x : X} (hx : ∀ u, xpJ M y u ≠ x) :
    (overwrite (frozenJ M π y f) t).2.1 x = t.2.1 x := by
  show ((frozenJ M π y f).2.1 x).getD (t.2.1 x) = _
  rw [frozenJ_k_none M π y f hx]
  rfl

theorem ow_k'J (t : SpongeKeys X Z) {x : X} (hx : ∀ u, (midJ M π y f u).1 ≠ x) :
    (overwrite (frozenJ M π y f) t).2.2 x = t.2.2 x := by
  show ((frozenJ M π y f).2.2 x).getD (t.2.2 x) = _
  rw [frozenJ_k'_none M π y f hx]
  rfl

theorem ow_hJ (t : SpongeKeys X Z) {z : Z} (hz : ∀ u, capJ M π y f u ≠ z) :
    (overwrite (frozenJ M π y f) t).1 z = t.1 z := by
  show ((frozenJ M π y f).1 z).getD (t.1 z) = _
  rw [frozenJ_h_none M π y f hz]
  rfl

end scheme

end leanSphincs.QuantumGame.Multi.Qrpm
