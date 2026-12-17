module

public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-!
# Record grades of the stopped runtime: `t = n + K + P`

Before the private base of a fresh message `m` is drawn, only the records whose labels a window of
`m` can reach matter (`eligible`). This file counts them on one diagonal basis state, by the source
of each record, and carries the count through arbitrary interactions.

* **Eligible labels** (`eligible`, `card_eligible_le`): `R` records with at most `k` labels each
  (one in the QROM, the incidence of the simulated ports in the QRPM) give at most `k * |R|`
  eligible labels. Records none of whose labels the message reaches (`Null`) are dropped for free
  (`eligible_sdiff`, `card_eligible_le_grade`).
* **Sources that add zero.** Structural honest work, whose labels no message window reaches,
  is `Null` (`null_structural`). Cells read by the stopped scan of **other** messages are `Null`
  for a fresh message (`null_visited_other`); visits for the same message would count in full
  (`eligible_visited`, `eligible_singleton_self`), which is why a repeated message replays and never
  redraws.
* **The record grade** (`grade E R = |R \ E|`), off the excluded cells `E` (structural cells and
  visited cells). A query or verifier call raises it by the number of cells it touches, an honest
  read outside the structural cells and a programmed point by one, a scan read and a structural
  honest read by zero.
* **Arbitrary paths** (`Ledger`, `Act`, `Step`, `Run`). `Run.grade_le` is the compositional
  invariant; `sum_charge_le` turns the charges into `ports · n + K + P`, and `Run.card_eligible_le`,
  `Run.card_eligible_le_counts` give the prior eligible bound `k (ports · n + K + P)` for a fresh
  message after any path, including rejected trials, repeats and the verifier's calls.
* **Scan transcripts** (`scanActs`, `Run.scanActs`): a stopped scan of `m` adds visited cells only,
  whatever its outcome.
-/

open Finset

namespace leanSphincs.QuantumGame.Stopped

namespace Grades

variable {M X Λ : Type} [DecidableEq X] [DecidableEq Λ]

/-! ## Eligible labels -/

section eligible

variable {addr : Base → Λ} {lab : X → Finset Λ}

/-- The labels of the records `R` that the address map `addr` of one message reaches: the only
inputs at which a window of that message can meet a record. -/
def eligible (addr : Base → Λ) (lab : X → Finset Λ) (R : Finset X) : Finset Λ :=
  (R.biUnion lab).filter fun l ↦ ∃ b, addr b = l

theorem mem_eligible {R : Finset X} {l : Λ} :
    l ∈ eligible addr lab R ↔ (∃ x ∈ R, l ∈ lab x) ∧ ∃ b, addr b = l := by
  simp [eligible]

theorem eligible_mono {R R' : Finset X} (h : R ⊆ R') :
    eligible addr lab R ⊆ eligible addr lab R' := fun _ hl ↦ by
  obtain ⟨⟨x, hx, hl⟩, hb⟩ := mem_eligible.1 hl
  exact mem_eligible.2 ⟨⟨x, h hx, hl⟩, hb⟩

/-- **The incidence count.** Records with at most `k` labels each give at most `k * |R|` eligible
labels. -/
theorem card_eligible_le {R : Finset X} {k : ℕ} (hk : ∀ x ∈ R, (lab x).card ≤ k) :
    (eligible addr lab R).card ≤ k * R.card :=
  (card_filter_le _ _).trans <| card_biUnion_le.trans <|
    (sum_le_sum hk).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])

/-- Records none of whose labels the message reaches. -/
def Null (addr : Base → Λ) (lab : X → Finset Λ) (N : Finset X) : Prop :=
  ∀ x ∈ N, ∀ l ∈ lab x, ∀ b, addr b ≠ l

theorem Null.union {N₁ N₂ : Finset X} (h₁ : Null addr lab N₁) (h₂ : Null addr lab N₂) :
    Null addr lab (N₁ ∪ N₂) := fun x hx ↦ by
  rcases mem_union.1 hx with hx | hx
  exacts [h₁ x hx, h₂ x hx]

theorem Null.mono {N N' : Finset X} (h : Null addr lab N') (hN : N ⊆ N') : Null addr lab N :=
  fun x hx ↦ h x (hN hx)

/-- `Null` records add no eligible label. -/
theorem eligible_sdiff {N : Finset X} (h : Null addr lab N) (R : Finset X) :
    eligible addr lab R = eligible addr lab (R \ N) := by
  refine Subset.antisymm (fun l hl ↦ ?_) (eligible_mono sdiff_subset)
  obtain ⟨⟨x, hx, hl⟩, b, hb⟩ := mem_eligible.1 hl
  exact mem_eligible.2 ⟨⟨x, mem_sdiff.2 ⟨hx, fun hxN ↦ h x hxN l hl b hb⟩, hl⟩, b, hb⟩

/-- At most `k` labels per record: at most `k * |R \ N|` eligible labels for `Null` records `N`. -/
theorem card_eligible_le_grade {N : Finset X} (h : Null addr lab N) {k : ℕ}
    (hk : ∀ x, (lab x).card ≤ k) (R : Finset X) :
    (eligible addr lab R).card ≤ k * (R \ N).card := by
  rw [eligible_sdiff h]
  exact card_eligible_le fun x _ ↦ hk x

end eligible

/-! ## Structural work and visited windows -/

section sources

variable (addr : M → Base → Λ) (lab : X → Finset Λ)

/-- Structural honest cells: no label of theirs is a message window input (their type byte is not
the digest's). -/
def Structural (St : Finset X) : Prop := ∀ x ∈ St, ∀ l ∈ lab x, ∀ m b, addr m b ≠ l

/-- Every visited pair `(m, x)` is a cell read for message `m` and carries labels of `m` only. -/
def Own (V : Finset (M × X)) : Prop := ∀ p ∈ V, ∀ l ∈ lab p.2, ∃ b, addr p.1 b = l

/-- Distinct messages have disjoint window inputs. -/
def Separated : Prop := ∀ m b m' b', addr m b = addr m' b' → m = m'

/-- The visited cells. -/
def visited (V : Finset (M × X)) : Finset X := V.image Prod.snd

variable {addr lab}

theorem null_structural {St : Finset X} (h : Structural addr lab St) (m : M) :
    Null (addr m) lab St :=
  fun x hx l hl b ↦ h x hx l hl m b

/-- **Windows visited for other messages add zero eligible labels for a fresh message.** -/
theorem null_visited_other {V : Finset (M × X)} (hown : Own addr lab V) (hsep : Separated addr)
    {m : M} (hm : ∀ p ∈ V, p.1 ≠ m) : Null (addr m) lab (visited V) := by
  intro x hx l hl b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨b', hb'⟩ := hown p hp l hl
  exact hm p hp (hsep _ _ _ _ (hb'.trans hb.symm))

/-- **Only same-message visits can be eligible.** -/
theorem eligible_visited [DecidableEq M] {V : Finset (M × X)} (hown : Own addr lab V)
    (hsep : Separated addr) (m : M) :
    eligible (addr m) lab (visited V) = eligible (addr m) lab (visited (V.filter (·.1 = m))) := by
  refine Subset.antisymm (fun l hl ↦ ?_) (eligible_mono (image_subset_image (filter_subset _ _)))
  obtain ⟨⟨x, hx, hlx⟩, b, hb⟩ := mem_eligible.1 hl
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨b', hb'⟩ := hown p hp l hlx
  exact mem_eligible.2 ⟨⟨p.2, mem_image.2 ⟨p, mem_filter.2 ⟨hp, hsep _ _ _ _ (hb'.trans hb.symm)⟩,
    rfl⟩, hlx⟩, b, hb⟩

/-- A cell read for `m` itself is eligible for `m` in full: a repeated message must replay. -/
theorem eligible_singleton_self {m : M} {x : X} (hown : ∀ l ∈ lab x, ∃ b, addr m b = l) :
    eligible (addr m) lab {x} = lab x := by
  ext l
  simp only [mem_eligible, mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hown l h⟩⟩

end sources

/-! ## The record grade -/

section grade

/-- The grade of the records `R` off the excluded cells `E`. -/
def grade (E R : Finset X) : ℕ := (R \ E).card

variable {E E' R R' : Finset X} {x : X}

theorem grade_le_card : grade E R ≤ R.card := card_le_card sdiff_subset

theorem grade_mono (h : R ⊆ R') : grade E R ≤ grade E R' :=
  card_le_card (sdiff_subset_sdiff h subset_rfl)

theorem grade_anti (h : E ⊆ E') : grade E' R ≤ grade E R :=
  card_le_card (sdiff_subset_sdiff subset_rfl h)

theorem grade_union_le (xs : Finset X) : grade E (xs ∪ R) ≤ grade E R + xs.card := by
  unfold grade
  rw [union_sdiff_distrib, add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_le_card sdiff_subset) _)

theorem grade_insert_le : grade E (insert x R) ≤ grade E R + 1 := by
  rw [insert_eq]
  exact (grade_union_le _).trans_eq (by rw [card_singleton])

theorem grade_insert_of_mem (hx : x ∈ E) : grade E (insert x R) = grade E R := by
  unfold grade
  rw [insert_sdiff_of_mem _ hx]

theorem grade_empty : grade E (∅ : Finset X) = 0 := by simp [grade]

end grade

/-! ## Arbitrary paths -/

/-- The classical record ledger of one diagonal basis state: the records and the visited pairs
`(message, cell)` of the stopped scans so far. -/
structure Ledger (M X : Type) where
  recs : Finset X
  vis : Finset (M × X)

/-- The basis-level actions of the runtime. -/
inductive Act (M X : Type)
  /-- One adversary or verifier call, through the cells its simulated ports touch. -/
  | query (xs : Finset X)
  /-- One trial read of the stopped scan of message `m`, rejected or accepted. -/
  | scan (m : M) (x : X)
  /-- One honest read. -/
  | honest (x : X)
  /-- One programmed point. -/
  | program (x : X)

variable [DecidableEq M]

/-- One step on a diagonal basis state: every new record is a touched cell (records may also
vanish, as under the compressed oracle). -/
inductive Step : Ledger M X → Act M X → Ledger M X → Prop
  | query {ℓ : Ledger M X} {xs R : Finset X} (h : R ⊆ xs ∪ ℓ.recs) :
      Step ℓ (.query xs) ⟨R, ℓ.vis⟩
  | scan {ℓ : Ledger M X} {m : M} {x : X} {R : Finset X} (h : R ⊆ insert x ℓ.recs) :
      Step ℓ (.scan m x) ⟨R, insert (m, x) ℓ.vis⟩
  | honest {ℓ : Ledger M X} {x : X} {R : Finset X} (h : R ⊆ insert x ℓ.recs) :
      Step ℓ (.honest x) ⟨R, ℓ.vis⟩
  | program {ℓ : Ledger M X} {x : X} {R : Finset X} (h : R ⊆ insert x ℓ.recs) :
      Step ℓ (.program x) ⟨R, ℓ.vis⟩

/-- A path of steps. -/
inductive Run : Ledger M X → List (Act M X) → Ledger M X → Prop
  | nil (ℓ : Ledger M X) : Run ℓ [] ℓ
  | cons {ℓ ℓ' ℓ'' : Ledger M X} {a : Act M X} {as : List (Act M X)} :
      Step ℓ a ℓ' → Run ℓ' as ℓ'' → Run ℓ (a :: as) ℓ''

/-- The charge of an action to the grade off the structural cells `St`. -/
def charge (St : Finset X) : Act M X → ℕ
  | .query xs => xs.card
  | .scan _ _ => 0
  | .honest x => if x ∈ St then 0 else 1
  | .program _ => 1

/-- The excluded cells of a ledger: the structural cells and the visited cells. -/
def excl (St : Finset X) (ℓ : Ledger M X) : Finset X := St ∪ visited ℓ.vis

theorem Step.vis_subset {ℓ ℓ' : Ledger M X} {a : Act M X} (h : Step ℓ a ℓ') : ℓ.vis ⊆ ℓ'.vis := by
  cases h
  all_goals first | exact subset_rfl | exact subset_insert _ _

theorem excl_mono (St : Finset X) {ℓ ℓ' : Ledger M X} (h : ℓ.vis ⊆ ℓ'.vis) :
    excl St ℓ ⊆ excl St ℓ' :=
  union_subset_union subset_rfl (image_subset_image h)

/-- **One step.** -/
theorem Step.grade_le (St : Finset X) {ℓ ℓ' : Ledger M X} {a : Act M X} (h : Step ℓ a ℓ') :
    grade (excl St ℓ') ℓ'.recs ≤ grade (excl St ℓ) ℓ.recs + charge St a := by
  cases h with
  | query h => exact (grade_mono h).trans (grade_union_le _)
  | @scan m x R h =>
    have hx : x ∈ excl St ⟨R, insert (m, x) ℓ.vis⟩ :=
      mem_union_right _ (mem_image.2 ⟨(m, x), mem_insert_self _ _, rfl⟩)
    calc grade (excl St ⟨R, insert (m, x) ℓ.vis⟩) R
        ≤ grade (excl St ⟨R, insert (m, x) ℓ.vis⟩) (insert x ℓ.recs) := grade_mono h
      _ = grade (excl St ⟨R, insert (m, x) ℓ.vis⟩) ℓ.recs := grade_insert_of_mem hx
      _ ≤ grade (excl St ℓ) ℓ.recs := grade_anti (excl_mono St (subset_insert _ _))
      _ = _ := rfl
  | @honest x R h =>
    refine (grade_mono h).trans ?_
    by_cases hx : x ∈ St
    · have hc : charge St (Act.honest (M := M) x) = 0 := by simp [charge, hx]
      rw [hc, add_zero]
      exact (grade_insert_of_mem (mem_union_left _ hx)).le
    · have hc : charge St (Act.honest (M := M) x) = 1 := by simp [charge, hx]
      rw [hc]
      exact grade_insert_le
  | program h => exact (grade_mono h).trans grade_insert_le

theorem Run.vis_subset {ℓ ℓ' : Ledger M X} {as : List (Act M X)} (h : Run ℓ as ℓ') :
    ℓ.vis ⊆ ℓ'.vis := by
  induction h with
  | nil => exact subset_rfl
  | cons hs _ ih => exact (hs.vis_subset).trans ih

/-- A visited pair is old or comes from a scan action of the path. -/
theorem Run.mem_vis {ℓ ℓ' : Ledger M X} {as : List (Act M X)} (h : Run ℓ as ℓ') {p : M × X}
    (hp : p ∈ ℓ'.vis) : p ∈ ℓ.vis ∨ Act.scan p.1 p.2 ∈ as := by
  induction h with
  | nil => exact Or.inl hp
  | @cons ℓ ℓ₁ ℓ₂ a as hs _ ih =>
    rcases ih hp with h₁ | h₁
    · cases hs with
      | @scan m x _ _ =>
        rcases mem_insert.1 h₁ with rfl | h₁
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h₁
      | _ => exact Or.inl h₁
    · exact Or.inr (List.mem_cons_of_mem _ h₁)

/-- **The compositional invariant.** Along any path the grade off the structural and visited cells
grows by at most the sum of the charges. -/
theorem Run.grade_le (St : Finset X) {ℓ ℓ' : Ledger M X} {as : List (Act M X)} (h : Run ℓ as ℓ') :
    grade (excl St ℓ') ℓ'.recs ≤ grade (excl St ℓ) ℓ.recs + (as.map (charge St)).sum := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact ih.trans (Nat.add_le_add_right (hs.grade_le St) _)

/-- The visited pairs keep their own labels along a path whose scan actions read own cells. -/
theorem Run.own {addr : M → Base → Λ} {lab : X → Finset Λ} {ℓ ℓ' : Ledger M X}
    {as : List (Act M X)} (h : Run ℓ as ℓ') (h₀ : Own addr lab ℓ.vis)
    (has : ∀ m x, Act.scan m x ∈ as → ∀ l ∈ lab x, ∃ b, addr m b = l) : Own addr lab ℓ'.vis :=
  fun p hp ↦ (h.mem_vis hp).elim (h₀ p) (has p.1 p.2)

/-- Adversary and verifier calls. -/
def isQuery : Act M X → Bool
  | .query _ => true
  | _ => false

/-- Honest reads. -/
def isHonest : Act M X → Bool
  | .honest _ => true
  | _ => false

/-- Programmed points. -/
def isProgram : Act M X → Bool
  | .program _ => true
  | _ => false

/-- **`t = ports · n + K + P`.** The charges of a path are at most `ports` per call (each call
touches at most `ports` cells), one per honest read and one per programmed point. -/
theorem sum_charge_le (St : Finset X) {ports : ℕ} (as : List (Act M X))
    (h : ∀ xs, Act.query xs ∈ as → xs.card ≤ ports) :
    (as.map (charge St)).sum ≤
      ports * as.countP isQuery + as.countP isHonest + as.countP isProgram := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ih := ih fun xs hxs ↦ h xs (List.mem_cons_of_mem _ hxs)
    rw [List.map_cons, List.sum_cons, List.countP_cons, List.countP_cons, List.countP_cons]
    cases a with
    | query xs =>
      have hxs := h xs List.mem_cons_self
      simp only [charge, isQuery, isHonest, isProgram, ite_true, Bool.false_eq_true, ite_false,
        add_zero, mul_add, mul_one]
      omega
    | scan m x =>
      simp only [charge, isQuery, isHonest, isProgram, Bool.false_eq_true, ite_false, add_zero]
      omega
    | honest x =>
      have hc : charge St (Act.honest (M := M) x) ≤ 1 := by
        show (if x ∈ St then 0 else 1) ≤ 1; split_ifs <;> omega
      simp only [isQuery, isHonest, isProgram, ite_true, Bool.false_eq_true, ite_false, add_zero]
      omega
    | program x =>
      simp only [charge, isQuery, isHonest, isProgram, ite_true, Bool.false_eq_true, ite_false,
        add_zero]
      omega

/-- **The prior eligible bound after any path.** For a message not scanned so far, the eligible
labels are at most `k` times the grade at the start plus the charges of the path. -/
theorem Run.card_eligible_le {addr : M → Base → Λ} {lab : X → Finset Λ} {St : Finset X}
    {ℓ ℓ' : Ledger M X} {as : List (Act M X)} (h : Run ℓ as ℓ') (hS : Structural addr lab St)
    (hown : Own addr lab ℓ'.vis) (hsep : Separated addr) {k : ℕ} (hk : ∀ x, (lab x).card ≤ k)
    {m : M} (hm : ∀ p ∈ ℓ'.vis, p.1 ≠ m) :
    (eligible (addr m) lab ℓ'.recs).card ≤
      k * (grade (excl St ℓ) ℓ.recs + (as.map (charge St)).sum) :=
  (card_eligible_le_grade ((null_structural hS m).union (null_visited_other hown hsep hm)) hk _).trans
    (Nat.mul_le_mul_left k (h.grade_le St))

/-- The empty ledger. -/
def Ledger.empty : Ledger M X := ⟨∅, ∅⟩

/-- **The prior eligible bound from the empty ledger**: `k (ports · n + K + P)` eligible labels for
a message never scanned, where `n` counts the adversary's and the verifier's calls, `K` the honest
reads and `P` the programmed points. -/
theorem Run.card_eligible_le_counts {addr : M → Base → Λ} {lab : X → Finset Λ} {St : Finset X}
    {ℓ' : Ledger M X} {as : List (Act M X)} (h : Run Ledger.empty as ℓ')
    (hS : Structural addr lab St) (hsep : Separated addr)
    (has : ∀ m x, Act.scan m x ∈ as → ∀ l ∈ lab x, ∃ b, addr m b = l) {k ports : ℕ}
    (hk : ∀ x, (lab x).card ≤ k) (hports : ∀ xs, Act.query xs ∈ as → xs.card ≤ ports)
    {m : M} (hm : ∀ x, Act.scan m x ∉ as) :
    (eligible (addr m) lab ℓ'.recs).card ≤
      k * (ports * as.countP isQuery + as.countP isHonest + as.countP isProgram) := by
  have hown : Own addr lab ℓ'.vis := h.own (fun p hp ↦ absurd hp (notMem_empty p)) has
  have hm' : ∀ p ∈ ℓ'.vis, p.1 ≠ m := fun p hp hpm ↦ by
    rcases h.mem_vis hp with h₁ | h₁
    · exact notMem_empty p h₁
    · exact hm p.2 (hpm ▸ h₁)
  refine (h.card_eligible_le hS hown hsep hk hm').trans (Nat.mul_le_mul_left k ?_)
  rw [show grade (excl St Ledger.empty) (Ledger.empty : Ledger M X).recs = 0 from grade_empty,
    zero_add]
  exact sum_charge_le St as hports

/-! ## Scan transcripts -/

section scan

variable {D Y : Type}

theorem mem_grindR_fst {hit : Y → Bool} {read : D → Y} {ds : List D} {p : D × Y}
    (hp : p ∈ grindR hit read ds) : p.1 ∈ ds := by
  induction ds with
  | nil => simp [grindR] at hp
  | cons d ds ih =>
    rw [grindR, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact List.mem_cons_self
    · split_ifs at hp with h
      · simp at hp
      · exact List.mem_cons_of_mem _ (ih hp)

/-- The scan actions of a transcript of message `m`. -/
def scanActs (m : M) (tr : List (X × Y)) : List (Act M X) := tr.map fun p ↦ Act.scan m p.1

theorem sum_charge_scanActs (St : Finset X) (m : M) (tr : List (X × Y)) :
    ((scanActs m tr).map (charge St)).sum = 0 := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    simp only [scanActs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    rfl

/-- **A stopped scan adds zero grade**, whatever its outcome: landing, rejections, exhaustion. -/
theorem Run.grade_scanActs (St : Finset X) {ℓ ℓ' : Ledger M X} {m : M} {tr : List (X × Y)}
    (h : Run ℓ (scanActs m tr) ℓ') : grade (excl St ℓ') ℓ'.recs ≤ grade (excl St ℓ) ℓ.recs :=
  (h.grade_le St).trans_eq (by rw [sum_charge_scanActs, add_zero])

/-- The trial reads of a window scan of `m` read cells of `m`. -/
theorem scanActs_own {addr : M → Base → X} {hit : Y → Bool} {read : X → Y} {m : M} {b : Base}
    {L : ℕ} {m' : M} {x : X}
    (hx : Act.scan m' x ∈ scanActs m (grindR hit read (window (addr m) b L))) :
    m' = m ∧ ∃ b', addr m b' = x := by
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hx
  cases he
  refine ⟨rfl, ?_⟩
  have := mem_grindR_fst hp
  simp only [window, List.mem_map] at this
  obtain ⟨i, -, hi⟩ := this
  exact ⟨_, hi⟩

end scan

end Grades

end leanSphincs.QuantumGame.Stopped
