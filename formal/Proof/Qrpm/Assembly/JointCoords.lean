module

public import Proof.Qrpm.Assembly.Monitored
public import Proof.Qrpm.Assembly.Publish
public import Proof.Qrpm.Assembly.JointPath
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

/-!
# The joint coordinates of the mass hybrid

A world `w : World` is one value of every joint coordinate `Paths.Joint.Coord`: the structural
rounds and the two key functions (`.inl`), and the 20-byte words of the private table (`.inr`).
It is exactly `GraphSigner.assign (assignment y f) T` for the table `table w`, the rounds `ys w`
and the keys `fs w` (`assign_world`, `worldEquiv`), so the uniform average over `T`, `y`, `f`
is the uniform average over `w` (`avg_world`, `avg_world_assign`, `monitored_eq_world`).

The present cells of `frozen` are witnessed by rounds: a `K` cell by `xp`, a `K'` cell by the
intermediate rate `(midAt ..).1`, an `H` cell by `capAt` (`frozen_h_witness`, `frozen_k_witness`,
`frozen_k'_witness`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

section world

variable [Params]

instance fintypeVal : ∀ j : Paths.Slot, Fintype (Val j)
  | .inl _ => inferInstanceAs (Fintype X)
  | .inr _ => inferInstanceAs (Fintype Z)

/-- One value of every joint coordinate. -/
abbrev World := (s : Paths.Joint.Coord) → GraphSigner.Field Val s

/-- The private table of a world. -/
def table (w : World) : Table := Qrom.Assembly.Chunks.split.symm fun c ↦ w (.inr c)

/-- The structural rounds of a world. -/
def ys (w : World) : Paths.Round → X := fun r ↦ w (.inl (.inl r))

/-- The two key functions of a world. -/
def fs (w : World) : JointKey := fun x ↦ w (.inl (.inr x))

theorem table_assign (y : Paths.Round → X) (f : JointKey) (T : Table) :
    table (assign (V := Val) (assignment y f) T) = T :=
  Qrom.Assembly.Chunks.split.symm_apply_apply T

theorem ys_assign (y : Paths.Round → X) (f : JointKey) (T : Table) :
    ys (assign (V := Val) (assignment y f) T) = y := rfl

theorem fs_assign (y : Paths.Round → X) (f : JointKey) (T : Table) :
    fs (assign (V := Val) (assignment y f) T) = f := rfl

theorem assign_world (w : World) : assign (V := Val) (assignment (ys w) (fs w)) (table w) = w := by
  funext s
  rcases s with (r | x) | c
  · rfl
  · rfl
  · exact congrFun (Qrom.Assembly.Chunks.split.apply_symm_apply fun c ↦ w (.inr c)) c

/-- The change of coordinates of the mass hybrid. -/
def worldEquiv : Table × (Paths.Round → X) × JointKey ≃ World where
  toFun x := assign (V := Val) (assignment x.2.1 x.2.2) x.1
  invFun w := (table w, ys w, fs w)
  left_inv x := Prod.ext (table_assign x.2.1 x.2.2 x.1) rfl
  right_inv := assign_world

/-- **Uniform reindexing**: averaging `T`, `y`, `f` in turn is averaging one world. -/
theorem avg_world (G : Table → (Paths.Round → X) → JointKey → ℝ≥0∞) :
    avg (fun T : Table ↦ avg fun y : Paths.Round → X ↦ avg fun f : JointKey ↦ G T y f) =
      avg fun w : World ↦ G (table w) (ys w) (fs w) := by
  rw [← avg_equiv worldEquiv, avg_prod]
  refine avg_congr fun T ↦ ?_
  rw [avg_prod]
  refine avg_congr fun y ↦ avg_congr fun f ↦ ?_
  change G T y f = G (table (assign (V := Val) (assignment y f) T)) y f
  rw [table_assign]

/-- **Uniform reindexing** of functions of the assigned values. -/
theorem avg_world_assign (F : World → ℝ≥0∞) :
    avg (fun T : Table ↦ avg fun y : Paths.Round → X ↦ avg fun f : JointKey ↦
      F (assign (V := Val) (assignment y f) T)) = avg F := by
  rw [avg_world (fun T y f ↦ F (assign (V := Val) (assignment y f) T))]
  exact avg_congr fun w ↦ congrArg F (assign_world w)

end world

section frozen

variable [Params] (mat : Mat) (π : Equiv.Perm (X × Z)) (y : Paths.Round → X) (f : JointKey)

theorem stored_rows_isSome (t : X ⊕ X) :
    (stored (rows mat π y f) t).isSome ↔ t ∈ ports mat π y f := by
  rw [stored, Couple.lookup_isSome_iff, Couple.mem_scanCells]
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact hqt ▸ hu
  · exact fun ht ↦ ⟨(t, f t), List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

theorem stored_rows_of_mem {t : X ⊕ X} (ht : t ∈ ports mat π y f) :
    stored (rows mat π y f) t = some (f t) :=
  Couple.lookup_of_fits (expose_graph _ f) (Couple.mem_scanCells.mpr ⟨(t, f t),
    List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩)

theorem inl_mem_ports (x : X) : Sum.inl x ∈ ports mat π y f ↔ ∃ r, xp mat y r = x := by
  simp [ports]

theorem inr_mem_ports (x : X) :
    Sum.inr x ∈ ports mat π y f ↔ ∃ r, (midAt mat π y f r).1 = x := by
  simp [ports]

/-- A present `H` cell of `frozen` is the capacity of a round. -/
theorem frozen_h_isSome (z : Z) :
    ((frozen mat π y f).1 z).isSome ↔ ∃ r, capAt mat π y f r = z := by
  unfold frozen installed
  dsimp only
  split <;> rename_i h <;> simp [h]

/-- A present `K` cell of `frozen` is the entering rate `xp` of a round. -/
theorem frozen_k_isSome (x : X) :
    ((frozen mat π y f).2.1 x).isSome ↔ ∃ r, xp mat y r = x :=
  (stored_rows_isSome mat π y f _).trans (inl_mem_ports mat π y f x)

/-- A present `K'` cell of `frozen` is the intermediate rate of a round. -/
theorem frozen_k'_isSome (x : X) :
    ((frozen mat π y f).2.2 x).isSome ↔ ∃ r, (midAt mat π y f r).1 = x :=
  (stored_rows_isSome mat π y f _).trans (inr_mem_ports mat π y f x)

/-- **Witness round of an `H` cell**, with its programmed value. -/
theorem frozen_h_witness {z : Z} {v : X} (h : (frozen mat π y f).1 z = some v) :
    ∃ r, capAt mat π y f r = z ∧ v = y r - (midAt mat π y f r).1 := by
  unfold frozen installed at h
  dsimp only at h
  split at h
  · rename_i he
    exact ⟨he.choose, he.choose_spec, (Option.some.inj h).symm⟩
  · cases h

/-- **Witness round of a `K` cell**, with its stored key. -/
theorem frozen_k_witness {x : X} {v : Z} (h : (frozen mat π y f).2.1 x = some v) :
    ∃ r, xp mat y r = x ∧ v = f (.inl x) := by
  obtain ⟨r, hr⟩ := (frozen_k_isSome mat π y f x).mp (by rw [h]; rfl)
  refine ⟨r, hr, Option.some.inj (h.symm.trans ?_)⟩
  exact stored_rows_of_mem mat π y f ((inl_mem_ports mat π y f x).mpr ⟨r, hr⟩)

/-- **Witness round of a `K'` cell**, with its stored key. -/
theorem frozen_k'_witness {x : X} {v : Z} (h : (frozen mat π y f).2.2 x = some v) :
    ∃ r, (midAt mat π y f r).1 = x ∧ v = f (.inr x) := by
  obtain ⟨r, hr⟩ := (frozen_k'_isSome mat π y f x).mp (by rw [h]; rfl)
  refine ⟨r, hr, Option.some.inj (h.symm.trans ?_)⟩
  exact stored_rows_of_mem mat π y f ((inr_mem_ports mat π y f x).mpr ⟨r, hr⟩)

end frozen

section monitored

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m : M) (b : Adversary Ports)

/-- **`monitored` over one world**: the table, rounds and keys averaged jointly, after the
public word and the permutation. -/
theorem monitored_eq_world :
    letI := p.params
    monitored p us uv m b =
      avg fun P : Word ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun w : World ↦
        flag (¬ publicHit p (P, table w) (ys w)) *
          (flag (Function.Injective (capAt (material p P (table w)) π (ys w) (fs w))) *
            avg fun R : Bases ↦ programmedWin π p P (table w) R us uv b (ys w) (fs w) m) := by
  let _ := p.params
  unfold monitored
  rw [avg_prod]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  refine avg_congr fun π ↦ ?_
  refine (avg_congr fun T ↦ avg_congr fun y ↦ (avg_mul _ _).symm).trans
    (avg_world fun T y f ↦ flag (¬ publicHit p (P, T) y) *
      (flag (Function.Injective (capAt (material p P T) π y f)) *
        avg fun R : Bases ↦ programmedWin π p P T R us uv b y f m))

end monitored

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
