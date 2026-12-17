module

public import Proof.Qrpm.Multi.Journal
public import Proof.Qrpm.Multi.Hardware
public import Proof.Qrpm.Assembly.DeployBook

@[expose] public section

/-!
# Deployment of one user's tail on the shared register

The tail of user `u`'s signer moves the label by `DeployTrial.moveR` at `u`'s material: the identity
on a failed search, otherwise the stamp of the issued batch. On the shared register:

* `safeJ_moveR`, `safeJ_tail`: the register stays safe, the issued batch pushed at `u` and every
  other user's batch list unchanged; in journal form, the batches of the journals after the new page
  at `u` (`batchesJ_tail`).
* `moveR_off`: the tail changes no database or hardwired cell of a registry off the shared frozen
  register (the static registry, the cells of the global saved list); hence it keeps the page event
  of every saved list off `fullJ` (`pageEv_moveR`) and the absence of hardwired registry cells
  (`offW_moveR`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Shared _root_.Quantum _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  Qrom.Assembly.Deploy GraphRuntime.Staged GraphRuntime.Staged.Pruning.Deploy
open _root_.Quantum.Sponge hiding dw
open scoped Classical

variable {n : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

/-! ## Safety through a tail -/

/-- **The tail of `u` keeps the shared register safe**, the issued batch pushed at `u` only. -/
theorem safeJ_moveR (hi : Function.Injective (capJ π p A T y f)) (u : Fin n)
    (tr : List (Base × HashOutput)) {bs : Fin n → List (@Batch p.params)}
    (c : DbReg X Z × Hw X Z) (h : SafeJ π p A T y f bs c.2) :
    SafeJ π p A T y f (Function.update bs u (DeployTrial.push π p (A u) (T u) (y u) f t (bs u) tr))
      (DeployTrial.moveR π p (A u) (T u) (y u) f t tr c).2 := by
  rw [DeployTrial.moveR_eq]
  unfold DeployTrial.push
  generalize DeployTrial.issued π p (A u) (T u) (y u) f t tr = o
  cases o with
  | none => rw [Function.update_eq_self]; exact h
  | some af => exact safeJ_stampOf hi u (some af) c h

/-- **The batches after a new page of `u`** are those of the tail's push at `u`, as members. -/
theorem batchesJ_tail (j : Fin n → @Journal p.params) (u : Fin n) (m : Req) (w : Word)
    (tr : List (Base × HashOutput)) (i : Fin n) (g : @Batch p.params) :
    g ∈ @batchesJ n p.params (@pushAt p.params n j u
        (DeployTrial.page π p (A u) (T u) (y u) f t m w tr)) i ↔
      g ∈ Function.update (@batchesJ n p.params j) u
        (DeployTrial.push π p (A u) (T u) (y u) f t (@batchesJ n p.params j u) tr) i := by
  let _ := p.params
  rw [batchesJ_pushAt]
  by_cases hiu : i = u
  · subst hiu
    rw [Function.update_self, Function.update_self,
      DeployTrial.mem_push π p (A i) (T i) (y i) f t (none_mem_batchesJ j i)]
    exact ⟨fun h ↦ (List.mem_cons.mp h).elim .inr .inl,
      fun h ↦ h.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)⟩
  · rw [Function.update_of_ne hiu, Function.update_of_ne hiu]

/-- **The tail of `u` keeps the register safe for the journals with its page at `u`.** -/
theorem safeJ_tail (hi : Function.Injective (capJ π p A T y f)) (j : Fin n → @Journal p.params)
    (u : Fin n) (m : Req) (w : Word) (tr : List (Base × HashOutput)) (c : DbReg X Z × Hw X Z)
    (h : SafeJ π p A T y f (@batchesJ n p.params j) c.2) :
    SafeJ π p A T y f (@batchesJ n p.params (@pushAt p.params n j u
        (DeployTrial.page π p (A u) (T u) (y u) f t m w tr)))
      (DeployTrial.moveR π p (A u) (T u) (y u) f t tr c).2 :=
  (safeJ_moveR hi u tr c h).batches fun i g ↦ (batchesJ_tail j u m w tr i g).symm

/-! ## Cells off the shared register -/

theorem exists_of_mem_cellsH {cs : List (HwProg X Z)} {z : Z} (h : z ∈ cellsH cs) :
    ∃ v, HwProg.programH z v ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    cases c with
    | programH z' v =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, List.mem_cons_self⟩
      · obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programK _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programK' _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩

theorem exists_of_mem_cellsK {cs : List (HwProg X Z)} {x : X} (h : x ∈ cellsK cs) :
    ∃ v, HwProg.programK x v ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    cases c with
    | programK x' v =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, List.mem_cons_self⟩
      · obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programH _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programK' _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩

theorem exists_of_mem_cellsK' {cs : List (HwProg X Z)} {x : X} (h : x ∈ cellsK' cs) :
    ∃ v, HwProg.programK' x v ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    cases c with
    | programK' x' v =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, List.mem_cons_self⟩
      · obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programH _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩
    | programK _ _ => obtain ⟨v', hv⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv⟩

/-- The label agrees on the cells of a registry, in all channels and both registers. -/
def AgreeOn (B : Triple.Registry X Z) (c c' : DbReg X Z × Hw X Z) : Prop :=
  (∀ z ∈ B.1, c'.1.1 z = c.1.1 z ∧ c'.2.1 z = c.2.1 z) ∧
    (∀ x ∈ B.2.1, c'.1.2.1 x = c.1.2.1 x ∧ c'.2.2.1 x = c.2.2.1 x) ∧
    ∀ x ∈ B.2.2, c'.1.2.2 x = c.1.2.2 x ∧ c'.2.2.2 x = c.2.2.2 x

/-- **A stamp of programs of the shared register leaves every registry off it untouched.** -/
theorem stamp3_agreeOn {B : Triple.Registry X Z} (hB : DeployTrial.OffW B (fullJ π p A T y f))
    {cs : List (HwProg X Z)} (hcs : ∀ c ∈ cs, ProgOf (fullJ π p A T y f) c)
    (c : DbReg X Z × Hw X Z) : AgreeOn B c (stamp3 cs (fullJ π p A T y f) c) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hm : z ∉ cellsH cs := fun hm ↦ by
      obtain ⟨v, hv⟩ := exists_of_mem_cellsH hm
      have e : (fullJ π p A T y f).1 z = some v := hcs _ hv
      rw [hB.1 z hz] at e
      cases e
    simp [stamp3, hm]
  · have hm : x ∉ cellsK cs := fun hm ↦ by
      obtain ⟨v, hv⟩ := exists_of_mem_cellsK hm
      have e : (fullJ π p A T y f).2.1 x = some v := hcs _ hv
      rw [hB.2.1 x hx] at e
      cases e
    simp [stamp3, hm]
  · have hm : x ∉ cellsK' cs := fun hm ↦ by
      obtain ⟨v, hv⟩ := exists_of_mem_cellsK' hm
      have e : (fullJ π p A T y f).2.2 x = some v := hcs _ hv
      rw [hB.2.2 x hx] at e
      cases e
    simp [stamp3, hm]

/-- **The tail of `u` leaves every registry off the shared register untouched.** -/
theorem moveR_off (hi : Function.Injective (capJ π p A T y f)) {B : Triple.Registry X Z}
    (hB : DeployTrial.OffW B (fullJ π p A T y f)) (u : Fin n) (tr : List (Base × HashOutput))
    (c : DbReg X Z × Hw X Z) :
    AgreeOn B c (DeployTrial.moveR π p (A u) (T u) (y u) f t tr c) := by
  rw [DeployTrial.moveR_eq]
  generalize DeployTrial.issued π p (A u) (T u) (y u) f t tr = o
  cases o with
  | none => exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | some af =>
    dsimp only
    rw [stampOf_eq hi]
    exact stamp3_agreeOn hB (progOf_fullJ hi u _) c

/-- **The tail keeps the page event of every saved list off the shared register.** -/
theorem pageEv_moveR (hi : Function.Injective (capJ π p A T y f)) {L : List Trial.Call}
    (hL : DeployTrial.OffW (Trial.pageReg π L) (fullJ π p A T y f)) (u : Fin n)
    (tr : List (Base × HashOutput)) {c : DbReg X Z × Hw X Z} (h : Trial.PageEv π L c.1) :
    Trial.PageEv π L (DeployTrial.moveR π p (A u) (T u) (y u) f t tr c).1 := by
  have ha := moveR_off (t := t) hi hL u tr c
  intro k hk
  obtain ⟨h1, h2, h3⟩ := h k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [(ha.2.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ c.1.1) hk))).1]
    exact h1
  · rw [(ha.2.2 _ (List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := fun c ↦ (Trial.wq π c.1 c.2).1) hk))).1]
    exact h2
  · rw [(ha.1 _ (List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := fun c ↦ Trial.cq π c.1 c.2) hk))).1]
    exact h3

/-- **The tail hardwires no cell of a registry off the shared register.** -/
theorem offW_moveR (hi : Function.Injective (capJ π p A T y f)) {B : Triple.Registry X Z}
    (hB : DeployTrial.OffW B (fullJ π p A T y f)) (u : Fin n) (tr : List (Base × HashOutput))
    {c : DbReg X Z × Hw X Z} (h : DeployTrial.OffW B c.2) :
    DeployTrial.OffW B (DeployTrial.moveR π p (A u) (T u) (y u) f t tr c).2 := by
  have ha := moveR_off (t := t) hi hB u tr c
  exact ⟨fun z hz ↦ (ha.1 z hz).2.trans (h.1 z hz), fun x hx ↦ (ha.2.1 x hx).2.trans (h.2.1 x hx),
    fun x hx ↦ (ha.2.2 x hx).2.trans (h.2.2 x hx)⟩

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
