module

public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Multi.RegFree
public import Proof.Qrpm.Assembly.BookClear

@[expose] public section

/-!
# The joint book through a keyed clear projection

The keyed clear projection of a first request of user `u` at message `m` with word `z`, restricted
to clean windows of a registry `Bg`: `G = clearOffₙ π p A w Bg D (u, m) z` on the common store.

* `shape_clearOffₙ`: the keyed clear family depends on the databases only through their shape, so
  it keeps `TotalDB.DecNoBot`.
* `cellsFixed_pageDJ`: the page of the saved list `L` fixes every cell of `pageReg π L`.
* `clearAt_cells_none`, `clearAt_freshAll`: on the keyed clear set, the frozen cells of every
  window label are compressed empty, and every `k` cell of user `u`'s window is fresh.
* `clear_alternativeₙ`: from `StateJ` on the registry `Bg` and the global grade, either the
  projection keeps at most `2^-512` of the weight (the window is not clean for `Bg`, the projection
  is empty; or it is not clean for the page registry, a held cell is erased), or the projected
  substate keeps `StateJ`, the global grade, and has every `k` cell of the window fresh.
* `clear_alternativeJ`: the case of the global trial registry `gReg` at the world `w`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Load _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.FixedSplit _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
open Spec Private QuantumBridge Stopped StaticWave StaticWave.GraphSigner _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid Pages
open Qrom.Assembly.Trial (Supp DSupp)
open Keyed (Key)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n)

local notation "Stₙ" => Live.State X Z (@Coord p.params n) (Fin n → M)

/-- **The keyed clear family is shape invariant**: the touched labels read only which cells are
filled. -/
theorem shape_clearOffₙ (Bg : StaticWave.Triple.Registry X Z) (D : QReg) (κ : Key n) (z : Word) :
    TotalDB.ShapeInvariant (clearOffₙ (M := M) π p A w Bg D κ z) := by
  let _ := p.params
  have hs {E E' : DbReg X Z} (h : TotalDB.shape E = TotalDB.shape E') (P root : Spec.Bytes) :
      touched P root (keys (fs w)).1 (keys (fs w)).2 π E =
        touched P root (keys (fs w)).1 (keys (fs w)).2 π E' := by
    have h₁ : Grades.supp E.1 = Grades.supp E'.1 := Finset.ext fun z ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg Prod.fst h) z))
    have h₂ : Grades.supp E.2.1 = Grades.supp E'.2.1 := Finset.ext fun x ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg (·.2.1) h) x))
    have h₃ : Grades.supp E.2.2 = Grades.supp E'.2.2 := Finset.ext fun x ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg (·.2.2) h) x))
    unfold touched
    rw [h₁, h₂, h₃]
  intro a b _ hsh h₂
  simp only [clearOffₙ, clearAt, clearKey, Set.mem_ofPred_eq, Set.mem_compl_iff,
    hs hsh, h₂]

/-- **The page fixes the cells of its registry** on the common store. -/
theorem cellsFixed_pageDJ (L : List Trial.Call) :
    ReadErase.CellsFixed (Trial.pageReg π L)
      (Trial.PageD (S := @Coord p.params n) (M := Fin n → M) π L) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨c.2.2.2, fun s hs ↦ (hs c hc).2.2⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.1, fun s hs ↦ (hs c hc).1⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.2.1, fun s hs ↦ (hs c hc).2.1⟩

variable {π p A w}

set_option maxRecDepth 20000 in
/-- **The labels of a keyed clear state**: no window label of `(u, m)` is touched by the live
databases or the hardwire. -/
theorem clearAt_untouched {D : QReg} {u : Fin n} {m : Req} {z : Word} {a : D × Stₙ}
    (ha : a ∈ clearAt π p A w D (u, m) z) {d : Lab}
    (hd : letI := p.params; d ∈ window (Prod.mk m) (base z) (limit p)) :
    letI := p.params
    d ∉ touched (A u).toList (rootBytes p (ys w u)) (keys (fs w)).1 (keys (fs w)).2 π a.2.1 ∧
      d ∉ touched (A u).toList (rootBytes p (ys w u)) (keys (fs w)).1 (keys (fs w)).2 π
        a.2.2.1 := by
  let _ := p.params
  have key : d ∉ touched (A u).toList (rootBytes p (ys w u)) (keys (fs w)).1 (keys (fs w)).2 π
        a.2.1 ∪ touched (A u).toList (rootBytes p (ys w u)) (keys (fs w)).1 (keys (fs w)).2 π
        a.2.2.1 ∪ aliasLabels (A u).toList (rootBytes p (ys w u)) (keys (fs w)).1
        (keys (fs w)).2 π m := by
    intro h
    simp only [clearAt, clearKey, cutP, cutRoot, Set.mem_compl_iff, Set.mem_ofPred_eq] at ha
    exact ha ⟨d, h, hd⟩
  rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at key
  exact key.1

/-- **A keyed clear state has the frozen cells of every window label compressed empty.** -/
theorem clearAt_cells_none {D : QReg} {u : Fin n} {m : Req} {z : Word} {a : D × Stₙ}
    (ha : a ∈ clearAt π p A w D (u, m) z) {d : Lab}
    (hd : letI := p.params; d ∈ window (Prod.mk m) (base z) (limit p)) :
    letI := p.params
    a.2.1.1 (capCell (keys (fs w)).1 (keys (fs w)).2 π
        (hmIn (A u).toList (rootBytes p (ys w u)) d)) = none ∧
      a.2.1.2.1 (hmIn (A u).toList (rootBytes p (ys w u)) d).1 = none ∧
      a.2.1.2.2 (rateOut (keys (fs w)).1 π (hmIn (A u).toList (rootBytes p (ys w u)) d)) =
        none := by
  let _ := p.params
  have hn := (clearAt_untouched ha hd).1
  rw [mem_touched] at hn
  simp only [incident, Load.mem_supp_iff, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hn
  exact hn

/-- **On the keyed clear set, every `k` cell of user `u`'s window is fresh.** -/
theorem clearAt_freshAll {D : QReg} (T : Table) (u : Fin n) (m : Req) (z : Word)
    {ρ : SubState (D × Stₙ)}
    (hc : QuerySupportedOn id (clearAt π p A w D (u, m) z) ρ.matrix) :
    letI := p.params
    QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) T (ys w u) (fs w) m)
      (window id (base z) (limit p)))) ρ.matrix := by
  let _ := p.params
  refine hc.imp fun a ha x hx ↦ ?_
  rw [Trial.cells_eq p (A u) T (ys w u) (fs w)] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  have hd : (m, b) ∈ window (Prod.mk m) (base z) (limit p) := by
    obtain ⟨i, hi, rfl⟩ := Diagonal.mem_window.mp hb
    exact Diagonal.mem_window.mpr ⟨i, hi, rfl⟩
  have h := clearAt_untouched ha hd
  simp only [Live.Fresh, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Live.entry_free _ _ _ _ π a.2.1 _ h.1, Live.entry_free _ _ _ _ π a.2.2.1 _ h.2⟩

variable {T : Fin n → Table} {y : Fin n → @Round p.params → X} {f : JointKey}
  {t : SpongeKeys X Z}

/-- **The joint book through a keyed clear projection**: the projection keeps at most `2^-512` of
the weight, or it keeps `StateJ` and the global grade and makes every `k` cell of user `u`'s window
fresh. -/
theorem clear_alternativeₙ {Bg : StaticWave.Triple.Registry X Z} {D : QReg}
    {inst : DecidableEq (D × Stₙ)} {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call}
    {g : ℕ} {ρ : SubState (D × Stₙ)} (hs : StateJ π p A T y f t Bg bs L ρ)
    (hg : GradedJ π p A T y f g ρ) (T' : Table) (u : Fin n) (m : Req) (z : Word) :
    letI := p.params
    Cut.wt (@Cut.retain _ _ inst (clearOffₙ π p A w Bg D (u, m) z) ρ) ≤
        ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ ∨
      (StateJ π p A T y f t Bg bs L
          (@Cut.retain _ _ inst (clearOffₙ π p A w Bg D (u, m) z) ρ) ∧
        GradedJ π p A T y f g (@Cut.retain _ _ inst (clearOffₙ π p A w Bg D (u, m) z) ρ) ∧
        QuerySupportedOn Prod.snd
          (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) T' (ys w u) (fs w) m)
            (window id (base z) (limit p))))
          (@Cut.retain _ _ inst (clearOffₙ π p A w Bg D (u, m) z) ρ).matrix) := by
  let _ := p.params
  rw [Book.retain_inst inst (inferInstance : DecidableEq (D × Stₙ))]
  obtain ⟨G, hGdef⟩ : ∃ G, G = clearOffₙ (M := M) π p A w Bg D (u, m) z := ⟨_, rfl⟩
  rw [← hGdef]
  by_cases hR : CleanK π p A w Bg (u, m) z
  swap
  · left
    have he : G = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha ↦ hR (by rw [hGdef] at ha; exact ha.1)
    rw [he, Cut.wt_retain]
    simp [diagMass]
  have hGc : G = clearAt π p A w D (u, m) z := hGdef.trans (clearOffₙ_of_clean hR)
  by_cases hP : CleanK π p A w (Trial.pageReg π L) (u, m) z
  swap
  · left
    refine (ReadErase.wt_retain_le_of_cellsFixed (cellsFixed_pageDJ π p L) ?_ ρ hs.reads).trans
      (mul_le_mul_left ?_ _)
    · simp only [CleanK, Clean, not_forall] at hP
      obtain ⟨d, hd, hoff⟩ := hP
      simp only [LabOff, not_and_or, not_not] at hoff
      rw [hGc]
      rcases hoff with h | h | h
      · exact .inl ⟨_, h, fun a ha ↦ (clearAt_cells_none ha hd).1⟩
      · exact .inr (.inl ⟨_, h, fun a ha ↦ (clearAt_cells_none ha hd).2.1⟩)
      · exact .inr (.inr ⟨_, h, fun a ha ↦ (clearAt_cells_none ha hd).2.2⟩)
    · rw [Load.card_rate, Load.card_capacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact max_le (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
  right
  have hI : StaticWave.Triple.Invariant Bg G := by rw [hGdef]; exact clearOffₙ_invariant D (u, m) z
  have hIP : StaticWave.Triple.Invariant (Trial.pageReg π L) G := by
    rw [hGdef]
    exact clearOffₙ_invariant_of D (u, m) z fun _ ↦ clearAt_invariant hP
  have hreads : DSupp (Trial.PageD π L) (Cut.retain G ρ).matrix := by
    convert Trial.dsupp_retain3 (Trial.PageD π L) (Trial.on_pageEv π L) (fun _ ↦ Iff.rfl)
      (G := G) (ρ := ρ) hIP hs.reads using 3
  refine ⟨⟨Cut.retain_supp G hs.safe, ?_, ⟨?_, Cut.retain_supp G hs.fixed.2⟩, hreads⟩,
    Cut.retain_supp G hg, ?_⟩
  · have hsh : TotalDB.ShapeInvariant G := by rw [hGdef]; exact shape_clearOffₙ π p A w Bg D _ z
    have h1 := TotalDB.decNoBot_retain (ρ := ρ) hsh
      ((Qrom.Assembly.Trial.dsupp_noBot_iff _).mp hs.total)
    refine (Qrom.Assembly.Trial.dsupp_noBot_iff _).mpr ?_
    convert h1 using 3
  · have hd : DSupp (StaticWave.Triple.secSet3 _ Bg t) ρ.matrix :=
      (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext hs.fixed.1)
    have hr : DSupp (StaticWave.Triple.secSet3 _ Bg t) (Cut.retain G ρ).matrix := by
      convert Trial.dsupp_retain3 (StaticWave.Triple.secSet3 _ Bg t)
        (StaticWave.Triple.on_secEvent3 Bg t) (fun _ ↦ Iff.rfl) (G := G) (ρ := ρ) hI hd using 3
    exact congrArg SubState.matrix ((Qrom.Assembly.Trial.ecut_eq_iff _ _).mpr hr)
  · rw [hGc]
    exact clearAt_freshAll T' u m z (Trial.supp_retain_self id (clearAt π p A w D (u, m) z) ρ)

/-- **The joint book through the keyed clear projection of the global trial registry** at the
world `w`. -/
theorem clear_alternativeJ {D : QReg} {inst : DecidableEq (D × Stₙ)}
    {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call} {g : ℕ} {ρ : SubState (D × Stₙ)}
    (hs : letI := p.params; StateJ π p A (table w) (ys w) (fs w) t (gReg (mats p A (table w)) (ys w) π t) bs L ρ)
    (hg : letI := p.params; GradedJ π p A (table w) (ys w) (fs w) g ρ) (u : Fin n) (m : Req)
    (z : Word) :
    letI := p.params
    Cut.wt (@Cut.retain _ _ inst
        (clearOffₙ π p A w (gReg (mats p A (table w)) (ys w) π t) D (u, m) z) ρ) ≤
        ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ ∨
      (StateJ π p A (table w) (ys w) (fs w) t (gReg (mats p A (table w)) (ys w) π t) bs L
          (@Cut.retain _ _ inst
            (clearOffₙ π p A w (gReg (mats p A (table w)) (ys w) π t) D (u, m) z) ρ) ∧
        GradedJ π p A (table w) (ys w) (fs w) g (@Cut.retain _ _ inst
            (clearOffₙ π p A w (gReg (mats p A (table w)) (ys w) π t) D (u, m) z) ρ) ∧
        QuerySupportedOn Prod.snd
          (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) (table w u) (ys w u) (fs w) m)
            (window id (base z) (limit p))))
          (@Cut.retain _ _ inst
            (clearOffₙ π p A w (gReg (mats p A (table w)) (ys w) π t) D (u, m) z) ρ).matrix) :=
  letI := p.params
  clear_alternativeₙ hs hg (table w u) u m z

end leanSphincs.QuantumGame.Multi.Qrpm

end
