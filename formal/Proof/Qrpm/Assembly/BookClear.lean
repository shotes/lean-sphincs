module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.ReadErase
public import Proof.Qrpm.Assembly.FixedSplitQrpm
public import Proof.Quantum.StaticWave.TotalDB
public import Proof.Qrom.Assembly.KeepBook
public import Proof.Qrpm.Assembly.RepeatPage
public import Proof.Qrpm.Assembly.TrialPublish
public import Proof.Qrpm.Assembly.TrialCross
public import Proof.Qrpm.Assembly.TrialRead

@[expose] public section

/-!
# The book through a first-request clear projection

The clear projection of a first request `(m, u)` restricted to clean windows of the registry of the
honest trials, `G = FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u`.

* `shape_clearOff`: the clear family depends on the databases only through their shape (the
  touched labels read only which cells are filled), so it keeps `TotalDB.DecNoBot`.
* `cellsFixed_pageD`: the page of the evidence `L` fixes every cell of its registry `pageReg π L`.
* `clear_alternative`: from `State` and the grade bound, either the projection keeps at most
  `2^-512` of the weight (the window is not clean for the trial registry, the projection is empty;
  or it is not clean for the page registry, `ReadErase.wt_retain_clear_le_of_not_clean`), or the
  projected substate keeps `State` and the grade bound and has every `k` cell of the window fresh
  (`Trial.clear_freshAll`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial GraphLabels
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {A : QReg}

/-- **The clear family is shape invariant**: the touched labels read only which cells are filled. -/
theorem shape_clearOff (B : Triple.Registry X Z) (m : Req) (u : Word) :
    TotalDB.ShapeInvariant (FixedSplit.clearOff M π p P y f B A m u) := by
  let _ := p.params
  have hs {D D' : DbReg X Z} (h : TotalDB.shape D = TotalDB.shape D') :
      Load.touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π D =
        Load.touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π D' := by
    have h₁ : Grades.supp D.1 = Grades.supp D'.1 := Finset.ext fun z ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg Prod.fst h) z))
    have h₂ : Grades.supp D.2.1 = Grades.supp D'.2.1 := Finset.ext fun x ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg (·.2.1) h) x))
    have h₃ : Grades.supp D.2.2 = Grades.supp D'.2.2 := Finset.ext fun x ↦ by
      rw [Load.mem_supp_iff, Load.mem_supp_iff]
      exact Iff.of_eq (congrArg (· = true) (congrFun (congrArg (·.2.2) h) x))
    unfold Load.touched
    rw [h₁, h₂, h₃]
  intro a b _ hsh h₂
  simp only [FixedSplit.clearOff, Pruning.clear, Set.mem_ofPred_eq, Set.mem_compl_iff,
    hs hsh, h₂]

/-- **The page fixes the cells of its registry.** -/
theorem cellsFixed_pageD (L : List Trial.Call) :
    ReadErase.CellsFixed (Trial.pageReg π L)
      (Trial.PageD (S := @Joint.Coord p.params) (M := M) π L) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨c.2.2.2, fun s hs ↦ (hs c hc).2.2⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.1, fun s hs ↦ (hs c hc).1⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.2.1, fun s hs ↦ (hs c hc).2.1⟩

/-- `Cut.retain` does not depend on the decidability instance. -/
theorem retain_inst {α : Type} [Fintype α] (i i' : DecidableEq α) (G : Set α) (ρ : SubState α) :
    @Cut.retain α _ i G ρ = @Cut.retain α _ i' G ρ := by
  cases Subsingleton.elim i i'
  rfl

/-- **The book through a clear projection**: the projection keeps at most `2^-512` of the weight,
or it keeps `State` and the grade bound and makes every `k` cell of the window fresh. -/
theorem clear_alternative {inst : DecidableEq (A × Store p M)} {bs : List (@Batch p.params)}
    {L : List Trial.Call} {n : ℕ}
    (m : Req) (u : Word) {ρ : SubState (A × Store p M)}
    (hs : State π p P T y f t bs L ρ) (hg : Trial.Graded π p (material p P T) y f n ρ) :
    Cut.wt (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u) ρ) ≤
        ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ ∨
      (State π p P T y f t bs L
          (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u) ρ) ∧
        Trial.Graded π p (material p P T) y f n
          (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u) ρ) ∧
        QuerySupportedOn Prod.snd
          (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base u) (limit p))))
          (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u)
            ρ).matrix) := by
  let _ := p.params
  rw [retain_inst inst (inferInstance : DecidableEq (A × Store p M))]
  obtain ⟨G, hGdef⟩ : ∃ G, G = FixedSplit.clearOff M π p P y f (reg π p P T y t) A m u :=
    ⟨_, rfl⟩
  rw [← hGdef]
  by_cases hR : FixedSplit.Clean π p P y f (reg π p P T y t) m u
  swap
  · left
    have he : G = ∅ := Set.eq_empty_of_forall_notMem fun a ha ↦ hR (by rw [hGdef] at ha; exact ha.1)
    rw [he, Cut.wt_retain]
    simp [diagMass]
  have hGc : G = Pruning.clear π p P y f M A m u :=
    hGdef.trans (FixedSplit.clearOff_of_clean π p P y f (reg π p P T y t) hR)
  by_cases hP : FixedSplit.Clean π p P y f (Trial.pageReg π L) m u
  swap
  · left
    rw [hGc]
    refine (congrArg Cut.wt (retain_inst _ _ _ ρ)).le.trans
      ((ReadErase.wt_retain_clear_le_of_not_clean π p P y f hP (cellsFixed_pageD π p L) ρ
        hs.reads).trans (mul_le_mul_left ?_ _))
    rw [Load.card_rate, Load.card_capacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact max_le (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
  right
  have hI : Triple.Invariant (reg π p P T y t) G :=
    by rw [hGdef]; exact FixedSplit.clearOff_invariant π p P y f (reg π p P T y t) A m u
  have hIP : Triple.Invariant (Trial.pageReg π L) G :=
    by
      rw [hGdef]
      exact FixedSplit.clearOff_invariant_of π p P y f (reg π p P T y t) A m u
        fun _ ↦ FixedSplit.clear_invariant π p P y f (Trial.pageReg π L) hP
  have hsafe : Supp {s | Deploy.Safe π p P T y f bs s} (Cut.retain G ρ).matrix :=
    Cut.retain_supp G hs.safe
  have hoff : QuerySupportedOn (fun a : A × Store p M ↦ a.2)
      {s | OffW (reg π p P T y t) s.2.1} (Cut.retain G ρ).matrix :=
    Cut.retain_supp G hs.fixed.2
  have hreads : DSupp (Trial.PageD π L) (Cut.retain G ρ).matrix := by
    convert Trial.dsupp_retain3 (Trial.PageD π L) (Trial.on_pageEv π L) (fun _ ↦ Iff.rfl)
      (G := G) (ρ := ρ) hIP hs.reads using 3
  have hgr : Trial.Graded π p (material p P T) y f n (Cut.retain G ρ) := by
    convert Trial.graded_retain π p (material p P T) y f G hg using 3
  refine ⟨⟨hsafe, ?_, ⟨?_, hoff⟩, hreads⟩, hgr, ?_⟩
  · have hsh : TotalDB.ShapeInvariant G := by rw [hGdef]; exact shape_clearOff π p P y f _ m u
    have h1 := TotalDB.decNoBot_retain (ρ := ρ) hsh
      ((Qrom.Assembly.Trial.dsupp_noBot_iff _).mp hs.total)
    refine (Qrom.Assembly.Trial.dsupp_noBot_iff _).mpr ?_
    convert h1 using 3
  · have hd : DSupp (Triple.secSet3 _ (reg π p P T y t) t) ρ.matrix :=
      (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext hs.fixed.1)
    have hr : DSupp (Triple.secSet3 _ (reg π p P T y t) t) (Cut.retain G ρ).matrix := by
      convert Trial.dsupp_retain3 (Triple.secSet3 _ (reg π p P T y t) t)
        (Triple.on_secEvent3 (reg π p P T y t) t) (fun _ ↦ Iff.rfl) (G := G) (ρ := ρ) hI hd using 3
    exact congrArg SubState.matrix ((Qrom.Assembly.Trial.ecut_eq_iff _ _).mpr hr)
  · have hc : QuerySupportedOn id (Pruning.clear π p P y f M A m u) (Cut.retain G ρ).matrix := by
      rw [hGc]
      exact Trial.supp_retain_self id (Pruning.clear π p P y f M A m u) ρ
    convert Trial.clear_freshAll π p P T y f m u (ρ := Cut.retain G ρ) hc using 1

end leanSphincs.QuantumGame.Qrpm.Book
