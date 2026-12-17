module

public import Proof.Qrpm.Assembly.DeploySafe

@[expose] public section

/-!
# One hardwired register for the structural forest of all users

All users share the permutation `π` and the structural keys `f`; user `i` has its own material
`material p (A i) (T i)` and round rates `y i`. The structural rows are indexed by
`Fin n × Round` (`capJ`, `valJ`), and the shared frozen register `fullJ` holds the `h` row of every
`(i, r)` and the `k`, `k'` rows of every user. The `k`, `k'` values `f (.inl x)`, `f (.inr x)` do
not depend on the user, so only the `h` channel needs the **joint** capacity injection.

* `full_within`: on injective joint capacities, every user's frozen register is inside `fullJ`;
  hence every structural program of every user agrees with `fullJ` (`progOf_fullJ`), the stamp of a
  user's batch is the stamp of `fullJ` on its cells (`stampOf_eq`), and a registry off `fullJ` is off
  every user's register and all its programs (`offW_full`, `progOff_user`).
* **Safe registers** (`SafeJ bs W`, with one list of installed batches per user): inside `fullJ`,
  every installed row of every user hardwired, and the `h` cell of the joint row `(i, r)` hardwired
  only if `r`'s position is a row of an installed batch of `i`. Stamping a batch at `u` pushes it at
  `u` and leaves the other slices (`safeJ_stamp`); only membership matters (`SafeJ.batches`).
* **Setup** (`initJ`, `safeJ_initJ`): the register after the setup batch `none` of every user, in any
  order and with repetitions (`stampSetups_eq`); it is safe with `[none]` at every user.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  Qrom.Assembly.Deploy GraphRuntime.Staged GraphRuntime.Staged.Pruning.Deploy
open _root_.Quantum.Sponge hiding dw
open scoped Classical

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey)

/-- The capacity of the joint structural row `(i, r)`. -/
noncomputable def capJ (q : Fin n × @Round p.params) : Z :=
  @capAt p.params (material p (A q.1) (T q.1)) π (y q.1) f q.2

/-- The `h` value programmed at the joint structural row `(i, r)`. -/
noncomputable def valJ (q : Fin n × @Round p.params) : X :=
  y q.1 q.2 - (@midAt p.params (material p (A q.1) (T q.1)) π (y q.1) f q.2).1

/-- **The shared frozen register** of the whole structural forest. -/
noncomputable def fullJ : Hw X Z :=
  (installed (capJ π p A T y f) (valJ π p A T y f),
    fun x ↦ if ∃ i, ((full π p (A i) (T i) (y i) f).2.1 x).isSome then some (f (.inl x)) else none,
    fun x ↦ if ∃ i, ((full π p (A i) (T i) (y i) f).2.2 x).isSome then some (f (.inr x)) else none)

variable {π p A T y f}

/-- Joint injectivity restricts to every user. -/
theorem capAt_injective (hi : Function.Injective (capJ π p A T y f)) (i : Fin n) :
    Function.Injective (@capAt p.params (material p (A i) (T i)) π (y i) f) :=
  fun r r' h ↦ (Prod.ext_iff.mp (hi (a₁ := (i, r)) (a₂ := (i, r')) h)).2

/-- The `h` cell of a joint row holds its value. -/
theorem fullJ_capJ (hi : Function.Injective (capJ π p A T y f)) (q : Fin n × @Round p.params) :
    (fullJ π p A T y f).1 (capJ π p A T y f q) = some (valJ π p A T y f q) := by
  have h : ∃ q', capJ π p A T y f q' = capJ π p A T y f q := ⟨q, rfl⟩
  show installed (capJ π p A T y f) (valJ π p A T y f) (capJ π p A T y f q) = _
  unfold installed
  rw [dite_eq_left h, hi h.choose_spec]

/-- A present `h` cell of `fullJ` is a joint structural capacity. -/
theorem fullJ_h_witness {z : Z} {v : X} (h : (fullJ π p A T y f).1 z = some v) :
    ∃ q, capJ π p A T y f q = z ∧ v = valJ π p A T y f q := by
  change installed (capJ π p A T y f) (valJ π p A T y f) z = some v at h
  unfold installed at h
  split at h
  · rename_i he
    exact ⟨he.choose, he.choose_spec, (Option.some.inj h).symm⟩
  · cases h

/-- **Every user's frozen register is inside the shared one.** -/
theorem full_within (hi : Function.Injective (capJ π p A T y f)) (i : Fin n) :
    Within (full π p (A i) (T i) (y i) f) (fullJ π p A T y f) := by
  let _ := p.params
  refine ⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩
  · obtain ⟨r, hr, hw⟩ := Joint.frozen_h_witness (material p (A i) (T i)) π (y i) f hz
    subst hr hw
    exact fullJ_capJ hi (i, r)
  · obtain ⟨-, -, hv⟩ := Joint.frozen_k_witness (material p (A i) (T i)) π (y i) f hx
    have he : ∃ j, ((full π p (A j) (T j) (y j) f).2.1 x).isSome := ⟨i, by rw [hx]; rfl⟩
    simp only [fullJ, ite_eq_left he, hv]
  · obtain ⟨-, -, hv⟩ := Joint.frozen_k'_witness (material p (A i) (T i)) π (y i) f hx
    have he : ∃ j, ((full π p (A j) (T j) (y j) f).2.2 x).isSome := ⟨i, by rw [hx]; rfl⟩
    simp only [fullJ, ite_eq_left he, hv]

variable (π p A T y f) in
/-- The structural programs of user `i`. -/
noncomputable abbrev progsAt (i : Fin n) (g : @Batch p.params) : List (HwProg X Z) :=
  @batchProgs p.params π (material p (A i) (T i)) (y i) f g

/-- **Every structural program of every user agrees with the shared register.** -/
theorem progOf_fullJ (hi : Function.Injective (capJ π p A T y f)) (i : Fin n)
    (g : @Batch p.params) : ∀ c ∈ progsAt π p A T y f i g, ProgOf (fullJ π p A T y f) c :=
  fun c hc ↦ progOf_within (full_within hi i)
    (@batchProgs_frozen p.params π (material p (A i) (T i)) (y i) f (capAt_injective hi i) g c hc)

/-- **The stamp of a user's batch is the stamp of the shared register** on its cells. -/
theorem stampOf_eq (hi : Function.Injective (capJ π p A T y f)) (i : Fin n) (g : @Batch p.params)
    (c : DbReg X Z × Hw X Z) :
    stampOf π p (A i) (T i) (y i) f g c = stamp3 (progsAt π p A T y f i g) (fullJ π p A T y f) c :=
  (listEff_eq_stamp3 _ _ (@batchProgs_frozen p.params π (material p (A i) (T i)) (y i) f
    (capAt_injective hi i) g) c).symm.trans (listEff_eq_stamp3 _ _ (progOf_fullJ hi i g) c)

/-- A registry off the shared register is off every user's register. -/
theorem offW_full {B : Triple.Registry X Z} (hB : DeployTrial.OffW B (fullJ π p A T y f))
    (hi : Function.Injective (capJ π p A T y f)) (i : Fin n) :
    DeployTrial.OffW B (full π p (A i) (T i) (y i) f) :=
  DeployTrial.offW_of_within (full_within hi i) hB

/-- **Every structural program of every user is off a registry off the shared register.** -/
theorem progOff_user {B : Triple.Registry X Z} (hB : DeployTrial.OffW B (fullJ π p A T y f))
    (hi : Function.Injective (capJ π p A T y f)) (i : Fin n) (g : @Batch p.params) :
    ∀ c ∈ progsAt π p A T y f i g, Triple.ProgOff B c :=
  fun c hc ↦ DeployTrial.progOff_of hB (progOf_fullJ hi i g c hc)

/-! ## Safe registers -/

variable (π p A T y f) in
/-- **A safe shared register** for the installed batches `bs i` of every user. -/
def SafeJ (bs : Fin n → List (@Batch p.params)) (W : Hw X Z) : Prop :=
  Within W (fullJ π p A T y f) ∧
    (∀ i, ∀ g ∈ bs i, ∀ c ∈ progsAt π p A T y f i g, ProgOf W c) ∧
    ∀ q : Fin n × @Round p.params, W.1 (capJ π p A T y f q) ≠ none →
      ∃ g ∈ bs q.1, q.2.1.1 ∈ @pathRows p.params g

/-- **A safe register depends on the batches only through their membership.** -/
theorem SafeJ.batches {bs bs' : Fin n → List (@Batch p.params)} {W : Hw X Z}
    (h : SafeJ π p A T y f bs W) (he : ∀ i g, g ∈ bs i ↔ g ∈ bs' i) : SafeJ π p A T y f bs' W :=
  ⟨h.1, fun i g hg ↦ h.2.1 i g ((he i g).2 hg),
    fun q hq ↦ let ⟨g, hg, hr⟩ := h.2.2 q hq; ⟨g, (he q.1 g).1 hg, hr⟩⟩

/-- A safe register has the hardwired cells of the shared register only. -/
theorem SafeJ.offW {bs : Fin n → List (@Batch p.params)} {W : Hw X Z} (h : SafeJ π p A T y f bs W)
    {B : Triple.Registry X Z} (hB : DeployTrial.OffW B (fullJ π p A T y f)) :
    DeployTrial.OffW B W :=
  DeployTrial.offW_of_within h.1 hB

/-- The `h` cells programmed by a batch of `i` are capacities of `i`'s rows of the batch. -/
theorem mem_cellsH_progsAt {i : Fin n} {g : @Batch p.params} {z : Z}
    (h : z ∈ cellsH (progsAt π p A T y f i g)) :
    ∃ r : @Round p.params, r.1.1 ∈ @pathRows p.params g ∧ z = capJ π p A T y f (i, r) := by
  obtain ⟨s, hs, r, hr, e⟩ := @mem_cellsH_batchProgs p.params π (material p (A i) (T i)) (y i) f g z h
  exact ⟨r, hr ▸ hs, e⟩

/-- **Stamping a batch of `u` keeps the register safe**, the batch pushed at `u` only. -/
theorem safeJ_stamp (hi : Function.Injective (capJ π p A T y f)) {bs : Fin n → List (@Batch p.params)}
    (u : Fin n) (g : @Batch p.params) (c : DbReg X Z × Hw X Z) (h : SafeJ π p A T y f bs c.2) :
    SafeJ π p A T y f (Function.update bs u (g :: bs u))
      (stamp3 (progsAt π p A T y f u g) (fullJ π p A T y f) c).2 := by
  refine ⟨within_stamp3 _ _ c h.1, fun i g' hg' c' hc' ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hiu : i = u
    · subst hiu
      rw [Function.update_self] at hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact progOf_stamp3 _ _ c hc' (progOf_fullJ hi i g' c' hc')
      · exact progOf_within (within_stamp3_self _ _ c h.1) (h.2.1 i g' hg' c' hc')
    · rw [Function.update_of_ne hiu] at hg'
      exact progOf_within (within_stamp3_self _ _ c h.1) (h.2.1 i g' hg' c' hc')
  · by_cases hm : capJ π p A T y f q ∈ cellsH (progsAt π p A T y f u g)
    · obtain ⟨r, hr, e⟩ := mem_cellsH_progsAt hm
      cases hi e
      exact ⟨g, by rw [Function.update_self]; exact List.mem_cons_self, hr⟩
    · have e : (stamp3 (progsAt π p A T y f u g) (fullJ π p A T y f) c).2.1 (capJ π p A T y f q) =
          c.2.1 (capJ π p A T y f q) := ite_eq_right hm
      rw [e] at hq
      obtain ⟨g', hg', hs⟩ := h.2.2 q hq
      refine ⟨g', ?_, hs⟩
      by_cases hqu : q.1 = u
      · rw [hqu, Function.update_self]
        exact List.mem_cons_of_mem _ (hqu ▸ hg')
      · rwa [Function.update_of_ne hqu]

/-- **A user's own stamp keeps the register safe** (`stampOf`, the label move of its install). -/
theorem safeJ_stampOf (hi : Function.Injective (capJ π p A T y f))
    {bs : Fin n → List (@Batch p.params)} (u : Fin n) (g : @Batch p.params)
    (c : DbReg X Z × Hw X Z) (h : SafeJ π p A T y f bs c.2) :
    SafeJ π p A T y f (Function.update bs u (g :: bs u))
      (stampOf π p (A u) (T u) (y u) f g c).2 := by
  rw [stampOf_eq hi]
  exact safeJ_stamp hi u g c h

/-! ## Setup of all users -/

variable (π p A T y f) in
/-- The `h`, `k`, `k'` cells of the setup batches of all users. -/
noncomputable def initJ : Hw X Z :=
  (fun z ↦ if ∃ i, z ∈ cellsH (progsAt π p A T y f i none) then (fullJ π p A T y f).1 z else none,
    fun x ↦ if ∃ i, x ∈ cellsK (progsAt π p A T y f i none) then (fullJ π p A T y f).2.1 x
      else none,
    fun x ↦ if ∃ i, x ∈ cellsK' (progsAt π p A T y f i none) then (fullJ π p A T y f).2.2 x
      else none)

variable (π p A T y f) in
/-- The setup stamps of the users of `l`, in order. -/
noncomputable def stampSetups (l : List (Fin n)) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  l.foldl (fun c i ↦ stampOf π p (A i) (T i) (y i) f none c) c

/-- **The setup stamps**: the shared register on the setup cells of the users of `l`, the rest kept;
the databases erased there. -/
theorem stampSetups_apply (hi : Function.Injective (capJ π p A T y f)) (l : List (Fin n))
    (c : DbReg X Z × Hw X Z) :
    stampSetups π p A T y f l c =
      ((fun z ↦ if ∃ i ∈ l, z ∈ cellsH (progsAt π p A T y f i none) then none else c.1.1 z,
        fun x ↦ if ∃ i ∈ l, x ∈ cellsK (progsAt π p A T y f i none) then none else c.1.2.1 x,
        fun x ↦ if ∃ i ∈ l, x ∈ cellsK' (progsAt π p A T y f i none) then none else c.1.2.2 x),
      (fun z ↦ if ∃ i ∈ l, z ∈ cellsH (progsAt π p A T y f i none) then (fullJ π p A T y f).1 z
          else c.2.1 z,
        fun x ↦ if ∃ i ∈ l, x ∈ cellsK (progsAt π p A T y f i none) then
          (fullJ π p A T y f).2.1 x else c.2.2.1 x,
        fun x ↦ if ∃ i ∈ l, x ∈ cellsK' (progsAt π p A T y f i none) then
          (fullJ π p A T y f).2.2 x else c.2.2.2 x)) := by
  induction l generalizing c with
  | nil => simp [stampSetups]
  | cons i l ih =>
    change stampSetups π p A T y f l (stampOf π p (A i) (T i) (y i) f none c) = _
    rw [ih, stampOf_eq hi]
    clear ih
    refine Prod.ext (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
      (funext fun x ↦ ?_))) (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
      (funext fun x ↦ ?_))) <;> simp only [stamp3, List.mem_cons, exists_eq_or_imp] <;>
      split_ifs <;> first | rfl | grind

/-- **The setup of all users**, in any order and with repetitions, gives `initJ` on the empty
register and keeps the databases empty. -/
theorem stampSetups_eq (hi : Function.Injective (capJ π p A T y f)) {l : List (Fin n)}
    (hl : ∀ i, i ∈ l) :
    stampSetups π p A T y f l (Pruning.Deploy.emptyDb, hwEmpty X Z) = (Pruning.Deploy.emptyDb, initJ π p A T y f) := by
  rw [stampSetups_apply hi]
  have e (P : Fin n → Prop) : (∃ i ∈ l, P i) ↔ ∃ i, P i :=
    ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, hl i, h⟩⟩
  simp only [e]
  refine Prod.ext (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (funext fun x ↦ ?_))) (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (funext fun x ↦ ?_))) <;>
    simp [Pruning.Deploy.emptyDb, hwEmpty, initJ, Database.empty]

/-- **After setup the register is safe**, with the batch `none` installed at every user. -/
theorem safeJ_initJ (hi : Function.Injective (capJ π p A T y f)) :
    SafeJ π p A T y f (fun _ ↦ [none]) (initJ π p A T y f) := by
  refine ⟨⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩, fun i g hg c hc ↦ ?_,
    fun q hq ↦ ?_⟩
  · simp only [initJ] at hz
    split_ifs at hz
    exact hz
  · simp only [initJ] at hx
    split_ifs at hx
    exact hx
  · simp only [initJ] at hx
    split_ifs at hx
    exact hx
  · rw [List.mem_singleton.mp hg] at hc
    have hp := progOf_fullJ hi i none c hc
    cases c with
    | programH z v =>
      change (if _ then _ else _) = some v
      rw [ite_eq_left ⟨i, mem_cellsH _ hc⟩]
      exact hp
    | programK x v =>
      change (if _ then _ else _) = some v
      rw [ite_eq_left ⟨i, mem_cellsK _ hc⟩]
      exact hp
    | programK' x v =>
      change (if _ then _ else _) = some v
      rw [ite_eq_left ⟨i, mem_cellsK' _ hc⟩]
      exact hp
  · simp only [initJ] at hq
    split_ifs at hq with hm
    · obtain ⟨i, hm⟩ := hm
      obtain ⟨r, hr, e⟩ := mem_cellsH_progsAt hm
      cases hi e
      exact ⟨none, List.mem_singleton_self _, hr⟩
    · exact absurd rfl hq

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
