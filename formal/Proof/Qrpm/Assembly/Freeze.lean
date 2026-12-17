module

public import Proof.Qrpm.Assembly.PathsBad
public import Proof.Qrpm.Assembly.CoreMain
public import Proof.Quantum.Stopped.Resample

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Paths

open Stopped QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

abbrev JointKey := X ⊕ X → Z

def keys := Equiv.sumArrowEquivProdArrow X X Z

/-- A uniform function on the tagged input is two independent uniform keys. -/
theorem avg_keys (g : (X → Z) → (X → Z) → ℝ≥0∞) :
    avg (fun f : JointKey ↦ g (keys f).1 (keys f).2) = avg fun k ↦ avg (g k) :=
  (avg_equiv keys (fun t ↦ g t.1 t.2)).trans (avg_prod _)

variable [Params] (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X)

def midAt (f : JointKey) (r : Round) : X × Z :=
  mid π (keys f).1 (entr M π (keys f).1 (keys f).2 y r.1.1 r.1.2.val)

def capAt (f : JointKey) (r : Round) : Z :=
  (midAt M π y f r).2 + f (.inr (midAt M π y f r).1)

noncomputable def ports (f : JointKey) : List (X ⊕ X) :=
  let rs := (Finset.univ : Finset Round).toList
  rs.map (fun r ↦ .inl (xp M y r)) ++ rs.map (fun r ↦ .inr (midAt M π y f r).1)

noncomputable def rows (f : JointKey) := expose (ports M π y f) f

/-- Even with shared `k` addresses, every visited key address is determined by
previous answers. The entering capacity is the only recursively computed part. -/
theorem stopped_keys (f g : JointKey) (h : ∀ p ∈ rows M π y f, g p.1 = p.2) :
    midAt M π y g = midAt M π y f ∧ capAt M π y g = capAt M π y f ∧
      rows M π y g = rows M π y f := by
  have he (x) (hx : x ∈ ports M π y f) : g x = f x :=
    h (x, f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hk (r : Round) : (keys g).1 (xp M y r) = (keys f).1 (xp M y r) :=
    he (.inl _) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, by simp, rfl⟩)))
  have hk' (r : Round) : g (.inr (midAt M π y f r).1) = f (.inr (midAt M π y f r).1) :=
    he (.inr _) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r, by simp, rfl⟩)))
  have step (r : Round)
      (he : entr M π (keys g).1 (keys g).2 y r.1.1 r.1.2.val =
        entr M π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) :
      midAt M π y g r = midAt M π y f r ∧ capAt M π y g r = capAt M π y f r := by
    have hm : midAt M π y g r = midAt M π y f r := by
      unfold midAt mid
      rw [he, entr_fst]
      have hi := hk r
      unfold xp at hi
      rw [hi]
    exact ⟨hm, by unfold capAt; rw [hm, hk']⟩
  have aux (s : Position) (j : ℕ) (hj : j < nBlk s) :
      entr M π (keys g).1 (keys g).2 y s j = entr M π (keys f).1 (keys f).2 y s j := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have hi : i < nBlk s := Nat.lt_of_succ_lt hj
      let r : Round := ⟨(s, ⟨i, hi.trans_le (nBlk_le s)⟩), hi⟩
      rw [entr, entr]
      exact congrArg (Prod.mk (yAt y s i + (bl M y s).getD (i+1) 0)) (step r (ih hi)).2
  have hm : midAt M π y g = midAt M π y f :=
    funext fun r ↦ (step r (aux _ _ r.property)).1
  have hc : capAt M π y g = capAt M π y f :=
    funext fun r ↦ (step r (aux _ _ r.property)).2
  refine ⟨hm, hc, ?_⟩
  have hp : ports M π y g = ports M π y f := by unfold ports; rw [hm]
  rw [rows, hp]
  exact expose_congr h

noncomputable def installed {D Y I : Type} (a : I → D) (v : I → Y) (d : D) : Option Y :=
  @dite _ (∃ i, a i = d) (Classical.propDecidable _) (fun h ↦ some (v h.choose)) (fun _ ↦ none)

theorem installed_get {D Y I : Type} (a : I → D) (v : I → Y) (d : D) (z : Y) :
    (installed a v d).getD z = @dite _ (∃ i, a i = d) (Classical.propDecidable _)
      (fun h ↦ v h.choose) (fun _ ↦ z) := by
  unfold installed
  split <;> rfl

def stored {D Y : Type} [DecidableEq D] (tr : List (D × Y)) (d : D) : Option Y := tr.lookup d

theorem installed_fill {D Y I : Type} [AddCommGroup Y] (T : MaskTable I D Y) (v : I → Y)
    (h : D → Y) :
    (fun z ↦ (installed (fun r ↦ T.cell r v) (fun r ↦ v r - T.off r v) z).getD (h z)) =
      T.fillV v h :=
  funext fun z ↦ installed_get _ _ z (h z)

noncomputable def frozen (f : JointKey) : Hw X Z :=
  (installed (capAt M π y f) (fun r ↦ y r - (midAt M π y f r).1),
    fun x ↦ stored (rows M π y f) (.inl x), fun x ↦ stored (rows M π y f) (.inr x))

theorem overwrite_frozen (f u : JointKey) (h : Z → X) :
    overwrite (frozen M π y f) (h, keys u) =
      ((table M π (keys f).1 (keys f).2).fillV y h, keys (program (rows M π y f) u)) := by
  exact Prod.ext (installed_fill (table M π (keys f).1 (keys f).2) y h) rfl

/-- Re-sample all three functions, retaining exactly the visited rows. -/
theorem freeze_law (F : SpongeKeys X Z → ℝ≥0∞) :
    avg (fun f : JointKey ↦ flag (Function.Injective (capAt M π y f)) *
      avg fun h ↦ F ((table M π (keys f).1 (keys f).2).fillV y h, keys f)) =
    avg fun f : JointKey ↦ flag (Function.Injective (capAt M π y f)) *
      avg fun t ↦ F (overwrite (frozen M π y f) t) := by
  let obs := fun f ↦ (capAt M π y f, midAt M π y f)
  let pay := fun d : (Round → Z) × (Round → X × Z) ↦ fun f : JointKey ↦
    flag (Function.Injective d.1) * avg fun h : Z → X ↦
      F ((fun z ↦ (installed d.1 (fun r ↦ y r - (d.2 r).1) z).getD (h z)), keys f)
  have hp (f u : JointKey) : pay (obs f) u = flag (Function.Injective (capAt M π y f)) *
      avg fun h ↦ F ((table M π (keys f).1 (keys f).2).fillV y h, keys u) := by
    exact congrArg (flag (Function.Injective (capAt M π y f)) * ·) (avg_congr fun h ↦
      congrArg F (Prod.ext (installed_fill (table M π (keys f).1 (keys f).2) y h) rfl))
  have hh := avg_program_stopped (rows M π y) obs (fun f ↦ expose_graph _ f)
    (fun f g e ↦ (stopped_keys M π y f g e).2.2)
    (fun f g e ↦ Prod.ext (stopped_keys M π y f g e).2.1 (stopped_keys M π y f g e).1) pay
  simp only [hp] at hh
  refine hh.trans (avg_congr fun f ↦ ?_)
  rw [avg_mul, avg_comm, avg_prod (fun t : SpongeKeys X Z ↦ F (overwrite (frozen M π y f) t))]
  refine congrArg (_ * ·) (avg_congr fun h ↦ ?_)
  exact (avg_congr fun u ↦ congrArg F (overwrite_frozen M π y f u h).symm).trans
    (avg_equiv keys (fun t ↦ F (overwrite (frozen M π y f) (h, t))))

/-- Freeze the coordinate first, then test the *overwritten* keys.  The predicate can
use both of those keys in full; it need not be a function of the disclosed rows. -/
theorem freeze_test_le (g : (X → Z) → (X → Z) → ℝ≥0∞) :
    (avg fun f : JointKey ↦ flag (Function.Injective (capAt M π y f)) *
      avg fun t : SpongeKeys X Z ↦ let u := overwrite (frozen M π y f) t; g u.2.1 u.2.2) ≤
    avg fun k : X → Z ↦ avg (g k) := by
  refine (freeze_law M π y (fun u ↦ g u.2.1 u.2.2)).symm.le.trans ?_
  rw [← avg_keys]
  refine avg_mono fun f ↦ ?_
  simp only [avg_const]
  exact (mul_le_mul' (flag_le_one _) le_rfl).trans_eq (one_mul _)

end leanSphincs.QuantumGame.Qrpm.Paths
