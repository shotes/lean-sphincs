module

public import Proof.Qrpm.Assembly.JointCoords

@[expose] public section

/-!
# Global coordinates: shared keys, tagged private fields

All users share one permutation and **one** pair of key functions `f`; the structural rounds and
the 18-byte private words are tagged by their user:

`Coord n = ((Fin n × Round) ⊕ (X ⊕ X)) ⊕ (Fin n × Loc)`.

The value type of a coordinate is that of its untagged local coordinate (`untag`, `Field`). User
`i`'s local coordinates enter by `tagAt i` (injective, the identity on key coordinates); a global
world restricts to user `i`'s local world (`restrict`), which reads the shared keys.

* `assign`, `worldEquiv`, `avg_world`: a world is exactly a vector of private tables, a vector of
  structural rounds and one key pair; the uniform world is the uniform triple.
* `avg_world_users`: the same with the per-user material `(T i, y i)` sampled as one independent
  product beside the shared keys.
* `restrict_assign`: user `i`'s restriction is the scalar world of `(T i, y i, f)`.
* `fs_update`, `restrict_update_ne`: resampling a non-key coordinate keeps the keys, resampling
  a coordinate of another user keeps a user's restriction.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge
open scoped ENNReal Classical

variable [Params] {n : ℕ}

/-- The global coordinates: tagged structural rounds, shared keys, tagged private words. -/
abbrev Coord (n : ℕ) :=
  ((Fin n × Paths.Round) ⊕ (X ⊕ X)) ⊕ (Fin n × Qrom.Assembly.Chunks.Loc)

/-- The local coordinate of a global one, forgetting the user. -/
def untag : Coord n → Paths.Joint.Coord
  | .inl (.inl t) => .inl (.inl t.2)
  | .inl (.inr x) => .inl (.inr x)
  | .inr c => .inr c.2

/-- The values of a global coordinate are those of its local coordinate. -/
abbrev Field (s : Coord n) : Type := GraphSigner.Field Paths.Val (untag s)

instance fintypeField (s : Coord n) : Fintype (Field s) :=
  inferInstanceAs (Fintype (GraphSigner.Field Paths.Val (untag s)))

noncomputable instance decEqField (s : Coord n) : DecidableEq (Field s) :=
  inferInstanceAs (DecidableEq (GraphSigner.Field Paths.Val (untag s)))

instance nonemptyField (s : Coord n) : Nonempty (Field s) := by
  rcases s with (t | x) | c
  · exact inferInstanceAs (Nonempty X)
  · exact inferInstanceAs (Nonempty Z)
  · exact inferInstanceAs (Nonempty Private.Word)

/-- One value of every global coordinate. -/
abbrev World (n : ℕ) := (s : Coord n) → Field s

/-- User `i`'s local coordinates in the global ones; the key coordinates are shared. -/
def tagAt (i : Fin n) : Paths.Joint.Coord → Coord n
  | .inl (.inl r) => .inl (.inl (i, r))
  | .inl (.inr x) => .inl (.inr x)
  | .inr c => .inr (i, c)

theorem untag_tagAt (i : Fin n) (s : Paths.Joint.Coord) : untag (tagAt i s) = s := by
  rcases s with (r | x) | c <;> rfl

theorem tagAt_injective (i : Fin n) : Function.Injective (tagAt (n := n) i) :=
  Function.LeftInverse.injective (untag_tagAt i)

/-- A key coordinate is the same for every user. -/
theorem tagAt_key (i : Fin n) (x : X ⊕ X) : tagAt i (.inl (.inr x)) = .inl (.inr x) := rfl

/-- A non-key coordinate of user `i` is not one of user `j ≠ i`. -/
theorem tagAt_ne {i j : Fin n} (h : i ≠ j) {s s' : Paths.Joint.Coord}
    (hs : ∀ x, s ≠ .inl (.inr x)) : tagAt i s ≠ tagAt j s' := by
  rcases s with (r | x) | c
  · rcases s' with (r' | x') | c' <;> simp [tagAt, h]
  · exact (hs x rfl).elim
  · rcases s' with (r' | x') | c' <;> simp [tagAt, h]

/-- User `i`'s local world: its rounds and words, and the shared keys. -/
def restrict (w : World n) (i : Fin n) : Joint.World
  | .inl (.inl r) => w (.inl (.inl (i, r)))
  | .inl (.inr x) => w (.inl (.inr x))
  | .inr c => w (.inr (i, c))

/-- The private table of user `i`. -/
def table (w : World n) (i : Fin n) : Private.Table := Joint.table (restrict w i)

/-- The structural rounds of user `i`. -/
def ys (w : World n) (i : Fin n) : Paths.Round → X := fun r ↦ w (.inl (.inl (i, r)))

/-- The shared key functions. -/
def fs (w : World n) : JointKey := fun x ↦ w (.inl (.inr x))

theorem ys_restrict (w : World n) (i : Fin n) : Joint.ys (restrict w i) = ys w i := rfl

theorem fs_restrict (w : World n) (i : Fin n) : Joint.fs (restrict w i) = fs w := rfl

theorem table_restrict (w : World n) (i : Fin n) : Joint.table (restrict w i) = table w i := rfl

theorem restrict_inr (w : World n) (i : Fin n) (c : Qrom.Assembly.Chunks.Loc) :
    restrict w i (.inr c) = w (.inr (i, c)) := rfl

theorem restrict_round (w : World n) (i : Fin n) (r : Paths.Round) :
    restrict w i (.inl (.inl r)) = w (.inl (.inl (i, r))) := rfl

/-- **The global world** of private tables, structural rounds and one key pair. -/
def assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X) (f : JointKey) : World n
  | .inl (.inl t) => y t.1 t.2
  | .inl (.inr x) => f x
  | .inr c => Qrom.Assembly.Chunks.split (T c.1) c.2

/-- **User `i`'s restriction is the scalar world** of its table, its rounds and the shared keys. -/
theorem restrict_assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X) (f : JointKey)
    (i : Fin n) :
    restrict (assign T y f) i = GraphSigner.assign (V := Paths.Val) (assignment (y i) f) (T i) := by
  funext s
  rcases s with (r | x) | c <;> rfl

theorem table_assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X) (f : JointKey) :
    table (assign T y f) = T :=
  funext fun i ↦ Qrom.Assembly.Chunks.split.symm_apply_apply (T i)

theorem ys_assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X) (f : JointKey) :
    ys (assign T y f) = y := rfl

theorem fs_assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X) (f : JointKey) :
    fs (assign T y f) = f := rfl

theorem assign_world (w : World n) : assign (table w) (ys w) (fs w) = w := by
  funext s
  rcases s with (t | x) | c
  · rfl
  · rfl
  · exact congrFun (Qrom.Assembly.Chunks.split.apply_symm_apply fun c ↦ w (.inr (_, c))) c.2

instance fintypeMaterial :
    Fintype ((Fin n → Private.Table) × (Fin n → Paths.Round → X) × JointKey) :=
  instFintypeProd _ _

/-- The change of coordinates: tables, rounds and keys are one world. -/
def worldEquiv :
    (Fin n → Private.Table) × (Fin n → Paths.Round → X) × JointKey ≃ World n where
  toFun x := assign x.1 x.2.1 x.2.2
  invFun w := (table w, ys w, fs w)
  left_inv x := Prod.ext (table_assign x.1 x.2.1 x.2.2) rfl
  right_inv := assign_world

/-- **Uniform reindexing**: averaging the tables, rounds and keys in turn is averaging one
world. -/
theorem avg_world (G : (Fin n → Private.Table) → (Fin n → Paths.Round → X) → JointKey → ℝ≥0∞) :
    avg (fun T : Fin n → Private.Table ↦ avg fun y : Fin n → Paths.Round → X ↦
      avg fun f : JointKey ↦ G T y f) = avg fun w : World n ↦ G (table w) (ys w) (fs w) := by
  rw [← avg_equiv worldEquiv, avg_prod]
  refine avg_congr fun T ↦ ?_
  rw [avg_prod]
  refine avg_congr fun y ↦ avg_congr fun f ↦ ?_
  change G T y f = G (table (assign T y f)) y f
  rw [table_assign]

/-- **Independent private material beside shared keys**: the uniform world samples the keys once
and the material `(T i, y i)` of the users as an independent product. -/
theorem avg_world_users (F : World n → ℝ≥0∞) :
    avg F = avg fun f : JointKey ↦ avg fun u : Fin n → Private.Table × (Paths.Round → X) ↦
      F (assign (fun i ↦ (u i).1) (fun i ↦ (u i).2) f) := by
  have h := avg_world (n := n) fun T y f ↦ F (assign T y f)
  simp only [assign_world] at h
  rw [← h]
  symm
  calc (avg fun f : JointKey ↦ avg fun u : Fin n → Private.Table × (Paths.Round → X) ↦
        F (assign (fun i ↦ (u i).1) (fun i ↦ (u i).2) f))
      = avg fun f : JointKey ↦ avg fun T : Fin n → Private.Table ↦
          avg fun y : Fin n → Paths.Round → X ↦ F (assign T y f) :=
        avg_congr fun f ↦ (avg_equiv (Equiv.arrowProdEquivProdArrow (Fin n)
          (fun _ ↦ Private.Table) (fun _ ↦ Paths.Round → X))
          (fun p ↦ F (assign p.1 p.2 f))).trans (avg_prod _)
    _ = _ := by
        rw [avg_comm]
        exact avg_congr fun T ↦ avg_comm _

/-- Resampling a non-key coordinate keeps the shared keys. -/
theorem fs_update (w : World n) {s : Coord n} (hs : ∀ x, s ≠ .inl (.inr x)) (v : Field s) :
    fs (Function.update w s v) = fs w := by
  funext x
  exact Function.update_of_ne (hs x).symm _ _

/-- Resampling a non-key coordinate of another user keeps a user's restriction. -/
theorem restrict_update_ne (w : World n) {i j : Fin n} (h : j ≠ i) {s : Paths.Joint.Coord}
    (hs : ∀ x, s ≠ .inl (.inr x)) (v : Field (tagAt j s)) :
    restrict (Function.update w (tagAt j s) v) i = restrict w i := by
  funext s'
  rcases s' with (r | x) | c
  · exact Function.update_of_ne (tagAt_ne h hs (s' := .inl (.inl r))).symm _ _
  · exact Function.update_of_ne (tagAt_ne h hs (s' := .inl (.inr x))).symm _ _
  · exact Function.update_of_ne (tagAt_ne h hs (s' := .inr c)).symm _ _

end leanSphincs.QuantumGame.Multi.Qrpm
