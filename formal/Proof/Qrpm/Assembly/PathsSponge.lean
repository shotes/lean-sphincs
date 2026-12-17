module

public import Proof.Quantum.Sponge.Assembly.Prep

@[expose] public section

/-!
# The cells of a sponge path in the transformed coordinates

For `φ = spongePerm (h, k, k') π` on `X × Z`, round `j` of absorbing the blocks `m` is entered at
`enter φ m j` (the rate after round `j - 1` plus block `j`, and the capacity after round `j - 1`);
its `k` cell is the entering rate, its `k'` cell the rate of `mid π k s = π (s.1, s.2 + k s.1)` and
its `h` cell the capacity `cap π k k' s` after the round (`absorb_take_succ`, `spongePerm_eq`).

* **Cover**: the logged reads of evaluating `m` are exactly the three cells of each round, in
  order (`spongeReads_eq`, `mem_spongeReads`); the database form is `agreesRounds_iff`.
* **Disjointness on a good database**: if `D` is good and holds the rounds of `m` and `m'`,
  rounds with distinct prefixes `m.take (j + 1) ≠ m'.take (j' + 1)` have distinct `h` cells
  (`cap_ne_of_good`) and distinct `k'` cells (`mid_ne_of_good`). Prefixes differ for distinct
  rounds of one path (`take_succ_ne_of_ne`) and for any rounds of paths with distinct first blocks
  (`take_succ_ne_of_head`). The `k` cells are not separated: distinct paths may share them.
-/

namespace leanSphincs.QuantumGame.Qrpm.Paths

open _root_.Quantum _root_.Quantum.Sponge

theorem getD_of_lt {α : Type} {l : List α} {j : ℕ} (d : α) (hj : j < l.length) :
    l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (hfg : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, hfg a List.mem_cons_self,
      ih fun x hx ↦ hfg x (List.mem_cons_of_mem a hx)]

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z]

/-- The state after `π` of a round entered at `s`. -/
def mid (π : Equiv.Perm (X × Z)) (k : X → Z) (s : X × Z) : X × Z := π (s.1, s.2 + k s.1)

/-- The capacity after a round entered at `s`: the round's `h` cell. -/
def cap (π : Equiv.Perm (X × Z)) (k k' : X → Z) (s : X × Z) : Z :=
  (mid π k s).2 + k' (mid π k s).1

theorem spongePerm_eq (π : Equiv.Perm (X × Z)) (h : Z → X) (k k' : X → Z) (s : X × Z) :
    spongePerm (h, k, k') π s = ((mid π k s).1 + h (cap π k k' s), cap π k k' s) :=
  rfl

/-- The state entering round `j` of absorbing `m`. Its rate is the round's `k` cell. -/
def enter (φ : Equiv.Perm (X × Z)) (m : List X) (j : ℕ) : X × Z :=
  ((absorb φ (m.take j)).1 + m.getD j 0, (absorb φ (m.take j)).2)

/-- The first round enters at the first block with zero capacity. -/
theorem enter_zero (φ : Equiv.Perm (X × Z)) (m : List X) : enter φ m 0 = (m.getD 0 0, 0) := by
  simp [enter, absorb]

theorem enter_fst_of_lt (φ : Equiv.Perm (X × Z)) {m : List X} {j : ℕ} (hj : j < m.length) :
    (enter φ m j).1 = (absorb φ (m.take j)).1 + m[j] := by
  rw [enter, getD_of_lt _ hj]

theorem absorb_take_succ (φ : Equiv.Perm (X × Z)) {m : List X} {j : ℕ} (hj : j < m.length) :
    absorb φ (m.take (j + 1)) = φ (enter φ m j) := by
  rw [List.take_succ_eq_append_getElem hj, absorb_append_singleton, absorbStep, enter,
    getD_of_lt _ hj]

/-- **A round of the transformed sponge**: the rate is the `k'`-cell's rate plus `h` at the new
capacity, the round's `h` cell. -/
theorem absorb_take_succ_eq (π : Equiv.Perm (X × Z)) (h : Z → X) (k k' : X → Z) {m : List X}
    {j : ℕ} (hj : j < m.length) :
    absorb (spongePerm (h, k, k') π) (m.take (j + 1)) =
      ((mid π k (enter (spongePerm (h, k, k') π) m j)).1 +
          h (cap π k k' (enter (spongePerm (h, k, k') π) m j)),
        cap π k k' (enter (spongePerm (h, k, k') π) m j)) := by
  rw [absorb_take_succ _ hj, spongePerm_eq]

theorem enter_append_of_lt (φ : Equiv.Perm (X × Z)) {m : List X} (l : List X) {j : ℕ}
    (hj : j < m.length) : enter φ (m ++ l) j = enter φ m j := by
  simp only [enter, List.take_append_of_le_length hj.le, getD_of_lt _ hj,
    getD_of_lt _ (show j < (m ++ l).length by simp; omega), List.getElem_append_left hj]

theorem enter_append_length (φ : Equiv.Perm (X × Z)) (m : List X) (b : X) :
    enter φ (m ++ [b]) m.length = ((absorb φ m).1 + b, (absorb φ m).2) := by
  simp [enter]

/-! ## Cover -/

variable (π : Equiv.Perm (X × Z)) (h : Z → X) (k k' : X → Z)

/-- The three reads of a round entered at `s`: its `k`, `k'` and `h` cells with their answers. -/
def roundCells (s : X × Z) : List (SpongeRead X Z) :=
  [.k s.1 (k s.1), .k' (mid π k s).1 (k' (mid π k s).1),
    .h (cap π k k' s) (h (cap π k k' s))]

/-- **The reads of an evaluation are the cells of its rounds.** -/
theorem spongeReads_eq (m : List X) :
    spongeReads π h k k' m = (List.range m.length).flatMap fun j ↦
      roundCells π h k k' (enter (spongePerm (h, k, k') π) m j) := by
  induction m using List.reverseRecOn with
  | nil => rfl
  | append_singleton m b ih =>
    rw [spongeReads_append_singleton, ih, List.length_append, List.length_singleton,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, enter_append_length]
    congr 1
    exact flatMap_congr' fun j hj ↦ by rw [enter_append_of_lt _ _ (List.mem_range.mp hj)]

theorem mem_spongeReads {m : List X} {e : SpongeRead X Z} :
    e ∈ spongeReads π h k k' m ↔
      ∃ j < m.length, e ∈ roundCells π h k k' (enter (spongePerm (h, k, k') π) m j) := by
  rw [spongeReads_eq, List.mem_flatMap]
  simp only [List.mem_range]

/-- The rounds held by a database, through the cells of the rounds. -/
theorem agreesRounds_iff {D : Dbs X Z} {m : List X} :
    AgreesRounds π h k k' D m ↔ ∀ j < m.length,
      D.k (enter (spongePerm (h, k, k') π) m j).1 =
          some (k (enter (spongePerm (h, k, k') π) m j).1) ∧
        D.k' (mid π k (enter (spongePerm (h, k, k') π) m j)).1 =
          some (k' (mid π k (enter (spongePerm (h, k, k') π) m j)).1) := by
  refine forall₂_congr fun j hj ↦ ?_
  simp only [mid, enter, getD_of_lt _ hj]

variable {π h k k'}

theorem agreesRounds_take {D : Dbs X Z} {m : List X} (hD : AgreesRounds π h k k' D m) (n : ℕ) :
    AgreesRounds π h k k' D (m.take n) := by
  intro j hj
  rw [List.length_take] at hj
  have hjn : j < n := lt_of_lt_of_le hj (min_le_left _ _)
  have := hD j (lt_of_lt_of_le hj (min_le_right _ _))
  simp only [List.take_take, Nat.min_eq_left hjn.le, List.getElem_take]
  exact this

/-! ## Disjointness on a good database -/

theorem isTail_cap {D : Dbs X Z} {m : List X} (hD : AgreesRounds π h k k' D m) {j : ℕ}
    (hj : j < m.length) :
    IsTail π D (absorbTail (spongePerm (h, k, k') π) (m.take (j + 1)))
      (cap π k k' (enter (spongePerm (h, k, k') π) m j)) := by
  have t := isTail_absorbTail π h k k' (agreesRounds_take hD (j + 1))
  rwa [absorb_take_succ_eq π h k k' hj] at t

theorem mid_mem_IP {D : Dbs X Z} {m : List X} (hD : AgreesRounds π h k k' D m) {j : ℕ}
    (hj : j < m.length) : mid π k (enter (spongePerm (h, k, k') π) m j) ∈ IP π D :=
  ⟨_, _, _, ⟨_, isTail_absorbTail π h k k' (agreesRounds_take hD j)⟩,
    ((agreesRounds_iff π h k k').mp hD j hj).1, rfl⟩

/-- **Distinct prefixes give distinct `h` cells** in a good database. -/
theorem cap_ne_of_good {D : Dbs X Z} (hG : Good π D) {m m' : List X}
    (hm : AgreesRounds π h k k' D m) (hm' : AgreesRounds π h k k' D m') {j j' : ℕ}
    (hj : j < m.length) (hj' : j' < m'.length) (hne : m.take (j + 1) ≠ m'.take (j' + 1)) :
    cap π k k' (enter (spongePerm (h, k, k') π) m j) ≠
      cap π k k' (enter (spongePerm (h, k, k') π) m' j') := by
  intro he
  have t := isTail_cap hm hj
  rw [he] at t
  exact hne (absorbTail_injective _ (hG.1 _ _ _ t (isTail_cap hm' hj')))

/-- **Distinct prefixes give distinct `k'` cells** in a good database. -/
theorem mid_ne_of_good {D : Dbs X Z} (hG : Good π D) {m m' : List X}
    (hm : AgreesRounds π h k k' D m) (hm' : AgreesRounds π h k k' D m') {j j' : ℕ}
    (hj : j < m.length) (hj' : j' < m'.length) (hne : m.take (j + 1) ≠ m'.take (j' + 1)) :
    (mid π k (enter (spongePerm (h, k, k') π) m j)).1 ≠
      (mid π k (enter (spongePerm (h, k, k') π) m' j')).1 := by
  intro he
  have e := hG.2 _ (mid_mem_IP hm hj) _ (mid_mem_IP hm' hj') he
  exact cap_ne_of_good hG hm hm' hj hj' hne (by rw [cap, cap, e])

omit [AddCommGroup X] in
theorem take_succ_ne_of_ne {m m' : List X} {j j' : ℕ} (hj : j < m.length) (hj' : j' < m'.length)
    (hne : j ≠ j') : m.take (j + 1) ≠ m'.take (j' + 1) := fun e ↦ by
  have := congrArg List.length e
  simp only [List.length_take] at this
  omega

omit [AddCommGroup X] in
theorem take_succ_ne_of_head {m m' : List X} (h0 : m.head? ≠ m'.head?) (j j' : ℕ) :
    m.take (j + 1) ≠ m'.take (j' + 1) := fun e ↦ h0 (by
  have := congrArg List.head? e
  simpa [List.head?_take] using this)

end leanSphincs.QuantumGame.Qrpm.Paths
