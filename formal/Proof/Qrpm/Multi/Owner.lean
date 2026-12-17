module

public import Proof.Qrpm.Parallel.ShortLeaf
public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

/-!
# Physical ownership of short tails

`GraphTarget.SlotHead` quantifies the public parameter existentially: a slot identifies a
position, not a key, and a union of the unmodified `mixed` targets of `n` users could carry `n`
targets at one tail. Ownership here is read off the **actual parameter bytes** of a tail's first
block, never off its slot:

* `TweakHead P b`, `Owns P t`: the first block of `t` opens a tweakable input under the parameter
  `P` (any domain, any payload). `Owns.unique`: the first block fixes the parameter
  (`Paths.tweak_head_inj`, the first 20 bytes at offset 0). Graph inputs (`owns_canonical`,
  honest prefixes `owns_take_honTail`), encoding openings (`encOpen_owns`) and static trials
  (`owns_trial`) are owned by their parameter; the empty tail by none.
* `DigestOwns P root t`: `t` is the one-block message digest input with the field `P` at
  `[20, 40)` and the root `root`. `DigestOwns.unique`: equal one-block inputs have equal parameter
  and root. Coverage tails (`Event.pairTail`) are digest tails (`digestOwns_of_pairTail`).
* `ownMixed M y sel`: the mixed structural target **restricted** to tails owned by `M.P`, all
  alternatives of all lengths kept. `ownMixed_unique`: two owner-filtered targets at one tail have
  the same parameter. It carries no target at a digest tail of any key (`ownMixed_pairTail`), at
  an honest structural prefix or a static trial of any key with another parameter or of its own key
  (`ownMixed_take_honTail`, `ownMixed_trial`).

At the world `(p, A, T, y)` of `n` users (`parOf`, `strAt`, `covAt`), the parameter of user `i`
has the bytes `A i` (`bytes_parOf`), so `Function.Injective A` makes ownership unique:
`strAt_owner_unique`, `covAt_owner_unique`; `covAt_of_strAt` separates structural targets from
coverage tails across keys; the static prefixes of every user carry no target of any user
(`strAt_take_honTail`, `strAt_trial`, `covAt_take_honTail`, `covAt_trial`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
  leanSphincs.Security.GraphView Concrete
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Paths
  leanSphincs.QuantumGame.Qrpm.GraphTarget leanSphincs.QuantumGame.Qrpm.MixedTarget
  leanSphincs.QuantumGame.Qrpm.FixedTrial

section Bytes

variable [Params]

/-! ## Tweakable heads -/

/-- `b` is the first block of a tweakable input under the parameter `P`. -/
def TweakHead (P : PublicParameter) (b : X) : Prop :=
  ∃ (dom : HashDomain) (pl : HashInput), (blocks (tweakableHashInput P dom pl)).head? = some b

/-- **`t` is owned by `P`**: its first block opens a tweakable input under `P`. -/
def Owns (P : PublicParameter) (t : List X) : Prop :=
  ∃ b, t.head? = some b ∧ TweakHead P b

variable {P P' : PublicParameter} {t : List X}

/-- **A first block fixes the parameter.** -/
theorem TweakHead.unique {b : X} (h : TweakHead P b) (h' : TweakHead P' b) : P = P' := by
  obtain ⟨d, pl, hb⟩ := h
  obtain ⟨d', pl', hb'⟩ := h'
  exact (tweak_head_inj (hb.trans hb'.symm)).2

/-- **The owner of a tail is unique.** -/
theorem Owns.unique (h : Owns P t) (h' : Owns P' t) : P = P' := by
  obtain ⟨b, hb, hP⟩ := h
  obtain ⟨b', hb', hP'⟩ := h'
  obtain rfl := Option.some_inj.1 (hb.symm.trans hb')
  exact hP.unique hP'

theorem not_owns_nil : ¬Owns P [] := fun ⟨_, hb, _⟩ ↦ by cases hb

/-- Ownership is read off the first block. -/
theorem Owns.of_head {t' : List X} (h : Owns P t) (he : t'.head? = t.head?) : Owns P t' :=
  let ⟨b, hb, hP⟩ := h
  ⟨b, he.trans hb, hP⟩

/-- **The blocks of a tweakable input are owned by its parameter.** -/
theorem owns_blocks_tweak (P : PublicParameter) (dom : HashDomain) (pl : HashInput) :
    Owns P (blocks (tweakableHashInput P dom pl)) :=
  ⟨_, head_blocks _, dom, pl, head_blocks _⟩

/-- **The first block of a canonical graph input** is a tweakable head of its parameter. -/
theorem tweakHead_canonical (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (s : Position) (v : CanonicalGraphLabels) {b : X}
    (h : (blocks (canonicalGraphInput P ots fts s v)).head? = some b) : TweakHead P b :=
  ⟨s.domain, (canonicalGraphSlots ots fts v s).flatMap (bytesLE hashBytes), h⟩

/-- A graph slot head with the parameter `P` is a tweakable head of `P`. -/
theorem tweakHead_of_slot {s : Position} {pl : HashInput} {b : X}
    (h : (blocks (tweakableHashInput P s.domain pl)).head? = some b) : TweakHead P b :=
  ⟨s.domain, pl, h⟩

/-- **An encoding opening is owned by its parameter.** -/
theorem encOpen_owns {data : PublicData} {K : OtsKey} {x : HashInput}
    (h : EncOpen P data t K x) : Owns P t := by
  obtain ⟨pl, hx⟩ := h.eq_tweak
  rw [← h.1, hx]
  exact owns_blocks_tweak _ _ _

/-- **A static trial singleton is owned by its parameter.** -/
theorem owns_trial (P : PublicParameter) (data : PublicData) (key : OtsKey) (c : ℕ) :
    Owns P [trialRate P data key c] := by
  rw [← blocks_keyTrial, keyTrial_eq]
  exact owns_blocks_tweak _ _ _

variable {M : Mat} {y : Round → X} {sel : Qrom.Assembly.SelMem}

theorem head?_honTail (M : Mat) (y : Round → X) (s : Position) :
    (honTail M y s).head? = some ((bl M y s).getD 0 0) := by
  simp [honTail, nBlk, List.range_succ_eq_map, xpAt]

/-- **A nonempty honest structural prefix is owned by its material's parameter.** -/
theorem owns_take_honTail (M : Mat) (y : Round → X) (s : Position) {j : ℕ} (hj : 0 < j) :
    Owns M.P ((honTail M y s).take j) :=
  ⟨_, by simp only [List.head?_take, show j ≠ 0 by omega, ↓reduceIte, head?_honTail],
    tweakHead_canonical M.P M.ots M.fts s (lab M y) (head?_bl M y s)⟩

/-! ## Digest tails -/

/-- **`t` is a digest tail of the parameter `P` and the root `root`.** -/
def DigestOwns (P : PublicParameter) (root : Digest) (t : List X) : Prop :=
  ∃ m R, t = blocks (messageDigestInput P root m R)

/-- **Equal digest inputs have equal parameter and root** (the fields at `[20, 40)` and
`[40, 60)`). -/
theorem messageDigestInput_param_root {root root' : Digest} {m m' : Message}
    {R R' : Randomness}
    (h : messageDigestInput P root m R = messageDigestInput P' root' m' R') :
    P = P' ∧ root = root' :=
  let h' := Security.messageDigestInput_injective h
  ⟨h'.1, h'.2.1⟩

/-- **A digest tail fixes its parameter and root.** -/
theorem DigestOwns.unique {root root' : Digest} (h : DigestOwns P root t)
    (h' : DigestOwns P' root' t) : P = P' ∧ root = root' := by
  obtain ⟨m, R, rfl⟩ := h
  obtain ⟨m', R', e⟩ := h'
  exact messageDigestInput_param_root (blocks_inj (by rw [length_hmsg, length_hmsg]) e)

/-- A coverage tail is a digest tail of its parameter and root. -/
theorem digestOwns_of_pairTail {root : Digest} {signed : Message → Randomness → Prop}
    (h : Event.pairTail P root signed t = true) : DigestOwns P root t := by
  obtain ⟨m, R, rfl, -⟩ := Event.pairTail_eq_true_iff.1 h
  exact ⟨m, R, rfl⟩

/-- **Two coverage tails at one tail have one parameter and one root.** -/
theorem pairTail_owner_unique {root root' : Digest} {signed signed' : Message → Randomness → Prop}
    (h : Event.pairTail P root signed t = true) (h' : Event.pairTail P' root' signed' t = true) :
    P = P' ∧ root = root' :=
  (digestOwns_of_pairTail h).unique (digestOwns_of_pairTail h')

/-- A digest tail is no coverage tail once its pair is signed. -/
theorem pairTail_hmsg_of_signed {root : Digest} {signed : Message → Randomness → Prop}
    {m : Message} {R : Randomness} (hs : signed m R) :
    Event.pairTail P root signed (blocks (messageDigestInput P root m R)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨m', R', e, hn⟩ := Event.pairTail_eq_true_iff.1 h
  obtain ⟨-, -, rfl, rfl⟩ :=
    Security.messageDigestInput_injective (blocks_inj (by rw [length_hmsg, length_hmsg]) e)
  exact hn hs

/-! ## The owner-filtered structural target -/

open scoped Classical in
/-- **The owner-filtered mixed target**: the mixed target of `M` on the tails owned by `M.P`. -/
noncomputable def ownMixed (M : Mat) (y : Round → X) (sel : Qrom.Assembly.SelMem) (t : List X) :
    Option (Bits 160) :=
  if Owns M.P t then mixed M y sel t else none

theorem ownMixed_of_owns (h : Owns M.P t) : ownMixed M y sel t = mixed M y sel t := by
  unfold ownMixed
  simp only [h, ↓reduceIte]

theorem ownMixed_of_not_owns (h : ¬Owns M.P t) : ownMixed M y sel t = none := by
  unfold ownMixed
  simp only [h, ↓reduceIte]

theorem ownMixed_eq_some_iff {v : Bits 160} :
    ownMixed M y sel t = some v ↔ Owns M.P t ∧ mixed M y sel t = some v := by
  by_cases h : Owns M.P t
  · rw [ownMixed_of_owns h]
    exact Iff.intro (fun e ↦ And.intro h e) fun e ↦ e.2
  · rw [ownMixed_of_not_owns h]
    exact Iff.intro (fun e ↦ by cases e) fun e ↦ absurd e.1 h

/-- An owner-filtered target is a mixed target (the unrestricted event contains the filtered
one). -/
theorem mixed_of_ownMixed {v : Bits 160} (h : ownMixed M y sel t = some v) :
    mixed M y sel t = some v :=
  (ownMixed_eq_some_iff.1 h).2

theorem owns_of_ownMixed {v : Bits 160} (h : ownMixed M y sel t = some v) : Owns M.P t :=
  (ownMixed_eq_some_iff.1 h).1

/-- **Two owner-filtered targets at one tail have one parameter.** -/
theorem ownMixed_unique {M' : Mat} {y' : Round → X} {sel' : Qrom.Assembly.SelMem}
    {v v' : Bits 160} (h : ownMixed M y sel t = some v) (h' : ownMixed M' y' sel' t = some v') :
    M.P = M'.P :=
  (owns_of_ownMixed h).unique (owns_of_ownMixed h')

/-- **An owner-filtered target sits on a tail of at most seven blocks.** -/
theorem length_le_of_ownMixed {v : Bits 160} (h : ownMixed M y sel t = some v) : t.length ≤ 7 :=
  JudgeCases.length_le_of_mixed (mixed_of_ownMixed h)

/-- **A digest tail of any key carries no owner-filtered target.** -/
theorem ownMixed_pairTail {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} (h : Event.pairTail parameter root signed t = true) :
    ownMixed M y sel t = none := by
  unfold ownMixed
  split_ifs
  · exact mixed_pairTail M y sel h
  · rfl

/-- A digest input of any key carries no owner-filtered target. -/
theorem ownMixed_hmsg (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    ownMixed M y sel (blocks (messageDigestInput P root m R)) = none := by
  unfold ownMixed
  split_ifs
  · exact mixed_hmsg M y sel P root m R rfl (length_blocks_hmsg _ _ _ _)
  · rfl

/-- **An honest structural prefix carries no owner-filtered target**, of its own key or of any key
whose parameter differs. -/
theorem ownMixed_take_honTail {M' : Mat} {y' : Round → X} (hM : M.P = M'.P → M = M' ∧ y = y')
    (s : Position) (j : ℕ) : ownMixed M y sel ((honTail M' y' s).take j) = none := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [List.take_zero]
    exact ownMixed_of_not_owns not_owns_nil
  by_cases ho : Owns M.P ((honTail M' y' s).take j)
  · obtain ⟨rfl, rfl⟩ := hM (ho.unique (owns_take_honTail M' y' s hj))
    rw [ownMixed_of_owns ho]
    exact mixed_take_honTail M y sel s j
  · exact ownMixed_of_not_owns ho

/-- **A static trial singleton carries no owner-filtered target**, of its own key (a static trial)
or of any key whose parameter differs. -/
theorem ownMixed_trial {M' : Mat} {y' : Round → X} (hM : M.P = M'.P → M = M' ∧ y = y')
    {q : OtsKey × ℕ} (hq : q ∈ trials) :
    ownMixed M y sel [trialRate M'.P (GraphView.publicData (lab M' y')) q.1 q.2] = none := by
  by_cases ho : Owns M.P [trialRate M'.P (GraphView.publicData (lab M' y')) q.1 q.2]
  · obtain ⟨rfl, rfl⟩ := hM (ho.unique (owns_trial _ _ _ _))
    rw [ownMixed_of_owns ho]
    exact mixed_trial M y sel hq
  · exact ownMixed_of_not_owns ho

/-- **A graph verifier input under the parameter `M.P`** keeps its mixed target. -/
theorem ownMixed_blocks_tweak (dom : HashDomain) (pl : HashInput) :
    ownMixed M y sel (blocks (tweakableHashInput M.P dom pl)) =
      mixed M y sel (blocks (tweakableHashInput M.P dom pl)) :=
  ownMixed_of_owns (owns_blocks_tweak _ _ _)

/-- **An encoding opening under `M.P`** keeps its mixed target. -/
theorem ownMixed_of_encOpen {K : OtsKey} {x : HashInput}
    (h : EncOpen M.P (GraphView.publicData (lab M y)) t K x) :
    ownMixed M y sel t = mixed M y sel t :=
  ownMixed_of_owns (encOpen_owns h)

end Bytes

/-! ## The world of `n` users -/

section World

open Spec Private

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X)

/-- The material of user `i`. -/
noncomputable abbrev matOf (i : Fin n) : @Mat p.params := Core.material p (A i) (T i)

/-- **The public parameter of user `i`**, the actual one of its key derivation. -/
noncomputable abbrev parOf (i : Fin n) : @PublicParameter p.params :=
  letI := p.params
  (matOf p A T i).P

/-- The public data of user `i`. -/
noncomputable abbrev dataOf (i : Fin n) : @PublicData p.params :=
  letI := p.params
  GraphView.publicData (lab (matOf p A T i) (y i))

/-- **The bytes of user `i`'s parameter are its word.** -/
theorem bytes_parOf (i : Fin n) :
    letI := p.params
    bytesLE hashBytes (parOf p A T i) = (A i).toList :=
  StaticWave.GraphSigner.par_bytes p (A i) (T i)

variable {p A T}

/-- **Distinct words, distinct parameters.** -/
theorem parOf_injective (hA : Function.Injective A) : Function.Injective (parOf p A T) := by
  intro i j h
  apply hA
  apply Vector.toList_inj.1
  rw [← bytes_parOf, ← bytes_parOf, h]

theorem parOf_eq_iff (hA : Function.Injective A) {i j : Fin n} :
    parOf p A T i = parOf p A T j ↔ i = j :=
  (parOf_injective hA).eq_iff

variable (p A T)

/-- **The owner-filtered structural target of user `i`**, at the selection vector `sel`. -/
noncomputable def strAt (sel : Fin n → @Qrom.Assembly.SelMem p.params) (i : Fin n) :
    List X → Option (Bits 160) :=
  letI := p.params
  ownMixed (matOf p A T i) (y i) (sel i)

/-- **The coverage tails of user `i`**: its digest tails at its root of the pairs `signed i`
does not exempt. -/
noncomputable def covAt (signed : Fin n → Message → @Randomness p.params → Prop)
    (i : Fin n) : List X → Bool :=
  letI := p.params
  Event.pairTail (parOf p A T i) (dataOf p A T y i).root (signed i)

variable {p A T y} {sel : Fin n → @Qrom.Assembly.SelMem p.params}
  {signed signed' : Fin n → Message → @Randomness p.params → Prop}

theorem strAt_eq_some_iff {i : Fin n} {t : List X} {v : Bits 160} :
    strAt p A T y sel i t = some v ↔
      (letI := p.params; Owns (parOf p A T i) t ∧ mixed (matOf p A T i) (y i) (sel i) t = some v) :=
  letI := p.params
  ownMixed_eq_some_iff

/-- **A tail owned by user `i`'s actual parameter keeps `i`'s mixed target.** -/
theorem strAt_of_owns {i : Fin n} {t : List X} (h : letI := p.params; Owns (parOf p A T i) t) :
    strAt p A T y sel i t = (letI := p.params; mixed (matOf p A T i) (y i) (sel i) t) :=
  letI := p.params
  ownMixed_of_owns h

/-- **A verifier input of user `i`** (a tweakable input under `i`'s actual parameter, any domain
and payload) keeps `i`'s mixed target. -/
theorem strAt_blocks_tweak (i : Fin n) (dom : @HashDomain p.params) (pl : HashInput) :
    strAt p A T y sel i (letI := p.params; blocks (tweakableHashInput (parOf p A T i) dom pl)) =
      (letI := p.params; mixed (matOf p A T i) (y i) (sel i)
        (blocks (tweakableHashInput (parOf p A T i) dom pl))) :=
  letI := p.params
  strAt_of_owns (owns_blocks_tweak _ _ _)

/-- **An encoding opening of user `i`** keeps `i`'s mixed target. -/
theorem strAt_of_encOpen {i : Fin n} {t : List X} {K : @OtsKey p.params} {x : HashInput}
    (h : letI := p.params; EncOpen (parOf p A T i) (dataOf p A T y i) t K x) :
    strAt p A T y sel i t = (letI := p.params; mixed (matOf p A T i) (y i) (sel i) t) :=
  letI := p.params
  strAt_of_owns (encOpen_owns h)

/-- **A digest input of user `i` at a pair `signed i` does not exempt** is a coverage tail of
`i`. -/
theorem covAt_of_not_signed {i : Fin n} {m : Message} {R : @Randomness p.params}
    (h : ¬signed i m R) :
    covAt p A T y signed i
      (letI := p.params; blocks (messageDigestInput (parOf p A T i) (dataOf p A T y i).root m R)) =
        true :=
  letI := p.params
  Event.pairTail_of_not_signed h

/-- **One structural owner per tail.** -/
theorem strAt_owner_unique (hA : Function.Injective A) {i j : Fin n} {t : List X} {v v' : Bits 160}
    (h : strAt p A T y sel i t = some v) (h' : strAt p A T y sel j t = some v') : i = j :=
  letI := p.params
  parOf_injective hA (ownMixed_unique h h')

/-- **One coverage owner per tail.** -/
theorem covAt_owner_unique (hA : Function.Injective A) {i j : Fin n} {t : List X}
    (h : covAt p A T y signed i t = true) (h' : covAt p A T y signed' j t = true) : i = j :=
  letI := p.params
  parOf_injective hA (pairTail_owner_unique h h').1

/-- **A coverage tail of any user carries no structural target of any user.** -/
theorem strAt_of_covAt {i j : Fin n} {t : List X} (h : covAt p A T y signed i t = true) :
    strAt p A T y sel j t = none :=
  letI := p.params
  ownMixed_pairTail h

/-- **A structural target of any user is no coverage tail of any user.** -/
theorem covAt_of_strAt {i j : Fin n} {t : List X} {v : Bits 160}
    (h : strAt p A T y sel i t = some v) : covAt p A T y signed j t = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [strAt_of_covAt hc] at h
  cases h

/-- Fewer unsigned pairs, fewer coverage tails. -/
theorem covAt_mono (hs : ∀ i m R, signed i m R → signed' i m R) {i : Fin n} {t : List X}
    (h : covAt p A T y signed' i t = true) : covAt p A T y signed i t = true := by
  let _ := p.params
  obtain ⟨m, R, e, hn⟩ := Event.pairTail_eq_true_iff.1 h
  exact Event.pairTail_eq_true_iff.2 ⟨m, R, e, fun h' ↦ hn (hs i m R h')⟩

/-- **The owner-filtered target of a structural tail is length bounded.** -/
theorem length_le_of_strAt {i : Fin n} {t : List X} {v : Bits 160}
    (h : strAt p A T y sel i t = some v) : t.length ≤ 7 :=
  letI := p.params
  length_le_of_ownMixed h

theorem length_of_covAt {i : Fin n} {t : List X} (h : covAt p A T y signed i t = true) :
    t.length = 1 :=
  letI := p.params
  JudgeCases.length_of_pairTail h

/-- **The honest prefixes of every user carry no structural target of any user.** -/
theorem strAt_take_honTail (hA : Function.Injective A) (i j : Fin n) (s : @Position p.params)
    (k : ℕ) :
    strAt p A T y sel i ((letI := p.params; honTail (matOf p A T j) (y j) s).take k) = none :=
  letI := p.params
  ownMixed_take_honTail (fun h ↦ by obtain rfl := parOf_injective hA h; exact ⟨rfl, rfl⟩) s k

/-- **The static trials of every user carry no structural target of any user.** -/
theorem strAt_trial (hA : Function.Injective A) (i j : Fin n) {q : @OtsKey p.params × ℕ}
    (hq : letI := p.params; q ∈ trials) :
    strAt p A T y sel i [letI := p.params; trialRate (parOf p A T j) (dataOf p A T y j) q.1 q.2] =
      none :=
  letI := p.params
  ownMixed_trial (fun h ↦ by obtain rfl := parOf_injective hA h; exact ⟨rfl, rfl⟩) hq

/-- **The honest prefixes of every user are no coverage tail of any user**, the digest parameter
of the coverage owner apart from the multi-round addresses. -/
theorem covAt_take_honTail {i : Fin n} (hP : letI := p.params; ParamApart (parOf p A T i))
    (j : Fin n) (s : @Position p.params) (k : ℕ) :
    covAt p A T y signed i ((letI := p.params; honTail (matOf p A T j) (y j) s).take k) = false :=
  letI := p.params
  pairTail_take_honTail _ _ hP s k

/-- **The static trials of every user are no coverage tail of any user.** -/
theorem covAt_trial (i j : Fin n) (key : @OtsKey p.params) (c : ℕ) :
    covAt p A T y signed i [letI := p.params; trialRate (parOf p A T j) (dataOf p A T y j) key c] =
      false :=
  letI := p.params
  pairTail_trial _ _ _ _

/-- **A digest input of user `i` at a signed pair is no coverage tail of any user**: another user's
parameter differs, and user `i` exempts the pair. -/
theorem covAt_hmsg_of_signed (hA : Function.Injective A) {i : Fin n} {m : Message}
    {R : @Randomness p.params} (hs : signed i m R) (j : Fin n) :
    covAt p A T y signed j
      (letI := p.params; blocks (messageDigestInput (parOf p A T i) (dataOf p A T y i).root m R)) =
        false := by
  let _ := p.params
  by_cases hij : j = i
  · subst hij
    exact pairTail_hmsg_of_signed hs
  · rw [Bool.eq_false_iff]
    intro h
    exact hij (parOf_injective hA
      (DigestOwns.unique (digestOwns_of_pairTail h) ⟨m, R, rfl⟩).1)

/-- A digest input of any user carries no structural target of any user. -/
theorem strAt_hmsg (i : Fin n) (P : @PublicParameter p.params) (root : @Digest p.params)
    (m : Message) (R : @Randomness p.params) :
    strAt p A T y sel i (letI := p.params; blocks (messageDigestInput P root m R)) = none :=
  letI := p.params
  ownMixed_hmsg P root m R

end World

end leanSphincs.QuantumGame.Multi.Qrpm

end
