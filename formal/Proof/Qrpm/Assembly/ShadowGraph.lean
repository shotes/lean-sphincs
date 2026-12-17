module

public import Proof.Qrpm.Assembly.ShadowEvent
public import Proof.Qrpm.Assembly.GraphTarget
public import Proof.Qrpm.Assembly.Publish

@[expose] public section

/-!
# The shadow event at the graph's labels: canonical inputs and missing frozen rows

`GraphTarget.graphTgt M y` gives every full-length tail of slot `s` the 160-bit target of `s`'s
label, **except** the honest tail `honTail M y s` (the tail of the canonical input). Here the
physical register is any `W ⊆ F` (`Sub W F`) with the live databases free on the hidden keys
(`NoContact F W D`), and the shadow event `Shadow.shadowBad` reads `union F D`.

* **Structural row hits** (`StructHit`): a full-length tail of slot `s` reaching the 160 bits of
  `s`'s label, canonical or not. `structHit_of_reads`: a verifier hit whose reads (through **any**
  functions, e.g. the physical `overwrite W t`) are held by a database is a structural row hit at
  its actual tail; physical reachability comes first, the shadow conversion after.
* **Uniform, any `W ⊆ F`** (`structHit_cases`): a physical structural row hit is a shadow hit or is
  at the honest tail; no injectivity hypothesis.
* **The frozen register's honest paths** (additional hypotheses: `F = frozen M π y f` on the mask
  `Function.Injective (capAt M π y f)`): `frozen_heldBy_honest` (the frozen register holds every
  read of every canonical input under the frozen functions, any `t`), `frozen_reaches_honTail`
  (the honest tail reaches the last coordinate in `union F D`, for every `D`).
* **Do not target the honest tail** (`reaches_honTail_label`, `mem_shadowBad_of_honest_target`): at
  an internal position the honest tail already reaches its label's 160 bits in `union F D`, so a
  shadow target at the honest tail puts **every** state in the shadow event.
* **Canonical hits** (`eq_of_reaches_honTail`, `structHit_cases_frozen`): a physical reach of the
  honest tail gives the last coordinate, so a canonical structural hit is the coordinate event
  `truncate160 (y (lastR s)) = tgt160 (lab M y s)`.
* **Missing rows, no phantom** (`RowsMissing`, `not_reaches_honTail_of_missing`): if `W` lacks a
  frozen `k` or `k'` row of a round of `s`, or the frozen `h` row of `s`'s last round, the honest
  tail reaches nothing physically.
* **The explicit extension** (`graphTgtExt`, `mem_shadowBad_of_ext`): the physical target that also
  targets the honest tail when `W` misses one of its rows; its physical event lies in the shadow
  event of the plain `graphTgt`, and at `W = F` the extension is `graphTgt` (`graphTgtExt_frozen`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Shadow

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths Event GraphTarget GraphLabels

variable [Params]

/-! ## Structural row hits -/

/-- **A structural row hit** against `U`: a full-length tail of slot `s` reaching the 160 bits of
`s`'s label, the honest tail included. -/
def StructHit (π : Equiv.Perm (X × Z)) (M : Mat) (y : Round → X) (U : Dbs X Z) (s : Position)
    (t : List X) : Prop :=
  slotOf t = some s ∧ t.length = nBlk s ∧ Reaches π U truncate160 t (tgt160 (lab M y s))

variable {π : Equiv.Perm (X × Z)} {M : Mat} {y : Round → X}

/-- **A verifier hit read through any functions is a structural row hit** at its actual tail: an
input at the address of `s` with a payload of `s`'s length, all of whose reads under `(h, k, k')` the
database `U` holds, and whose truncated Keccak-256 is the label's. -/
theorem structHit_of_reads {h : Z → X} {k k' : X → Z} {U : Dbs X Z} {P : PublicParameter}
    {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks (tweakableHashInput P s.domain pl)), e.HeldBy U)
    (hhit : truncateHash (spongeKeccak (spongePerm (h, k, k') π)
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    StructHit π M y U s
      (absorbTail (spongePerm (h, k, k') π) (blocks (tweakableHashInput P s.domain pl))) := by
  set x := tweakableHashInput P s.domain pl
  have hlen : (blocks x).length = nBlk s := by
    rw [length_blocks, length_tweak, hpl]
    rfl
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact nBlk_pos s)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil hnil
  refine ⟨slotOf_eq_some (b := c) ?_ ⟨P, pl, hpl, by rw [hcl]; rfl⟩, by
    rw [length_absorbTail, hlen], ?_⟩
  · rw [head?_absorbTail, hcl]
    rfl
  · have r := reaches_of_agrees π h k k' (out := truncate160) hnil hag (hh hnil)
    rwa [truncate160_eq_tgt160 (x := spongeHash (spongePerm (h, k, k') π) (blocks x)) hhit] at r

variable {Mem : Type} {N : ℕ}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **Uniform, any `W ⊆ F`**: a physical structural row hit is a shadow hit of `graphTgt`, or it is
at the honest tail. -/
theorem structHit_cases {F W D : DbReg X Z} {m : Mem} (hs : Sub W F) (hc : NoContact F W D)
    (hF : dbGrade F ≤ N) {s : Position} {t : List X} (hh : StructHit π M y (union W D) s t)
    (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F (fun _ _ ↦ graphTgt M y) covTail d ∨ t = honTail M y s := by
  obtain ⟨hs', hl, hr⟩ := hh
  by_cases ht : t = honTail M y s
  · exact .inr ht
  · exact .inl (mem_shadowBad_of_struct hs hc hF (graphTgt_eq_some_iff.2 ⟨s, hs', hl, ht, rfl⟩) hr)

/-! ## Tails of prefixes -/

theorem absorbTail_take (φ : Equiv.Perm (X × Z)) (m : List X) (n : ℕ) :
    absorbTail φ (m.take n) = (absorbTail φ m).take n := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_absorbTail, List.getElem?_take, List.getElem?_take, getElem?_absorbTail,
    List.take_take]
  split_ifs with hi
  · rw [Nat.min_eq_left hi.le]
  · rfl

/-- A tail splits at round `j` into the tail of the first `j` blocks, the rate entering round `j`,
and the rest. -/
theorem absorbTail_split (φ : Equiv.Perm (X × Z)) {m : List X} {j : ℕ} (hj : j < m.length) :
    absorbTail φ m =
      absorbTail φ (m.take j) ++ [(enter φ m j).1] ++ (absorbTail φ m).drop (j + 1) := by
  conv_lhs => rw [← List.take_append_drop (j + 1) (absorbTail φ m)]
  rw [← absorbTail_take, List.take_succ_eq_append_getElem hj, absorbTail_append_singleton,
    enter_fst_of_lt φ hj]

/-! ## The frozen register's honest paths -/

section frozen

variable {f : JointKey}

/-- The frozen functions are the actual functions of the frozen register at a sample. -/
theorem tab_of_frozen (hf : Function.Injective (capAt M π y f)) {h : Z → X} {k k' : X → Z}
    {t : SpongeKeys X Z} (hw : (h, k, k') = overwrite (frozen M π y f) t) :
    (table M π k k').tab h = y := by
  have e := tab_overwrite M π y hf t
  rw [← hw] at e
  exact e

/-- **The honest rounds are the frozen rows**: round `j` of the canonical input of `s` under the
frozen functions enters at the structural round state, whose `k'` row is the frozen intermediate
rate and whose `h` row is the frozen capacity. -/
theorem honest_round (hf : Function.Injective (capAt M π y f)) {h : Z → X} {k k' : X → Z}
    {t : SpongeKeys X Z} (hw : (h, k, k') = overwrite (frozen M π y f) t) (s : Position) (j : ℕ)
    (hj : j < nBlk s) :
    enter (spongePerm (h, k, k') π) (bl M y s) j = entr M π k k' y s j ∧
      (mid π k (entr M π k k' y s j)).1 =
        (midAt M π y f ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩).1 ∧
      cap π k k' (entr M π k k' y s j) =
        capAt M π y f ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩ := by
  have hT := tab_of_frozen hf hw
  obtain ⟨h0, kk⟩ := t
  obtain ⟨u, rfl⟩ := keys.surjective kk
  rw [overwrite_frozen] at hw
  have hk : k = (keys (Stopped.program (rows M π y f) u)).1 := congrArg (fun p : SpongeKeys X Z ↦ p.2.1) hw
  have hk' : k' = (keys (Stopped.program (rows M π y f) u)).2 :=
    congrArg (fun p : SpongeKeys X Z ↦ p.2.2) hw
  subst hk hk'
  obtain ⟨hm, hc, -⟩ := stopped_keys M π y f _ (program_rows M π y f u)
  have hen := enter_bl M π (keys (Stopped.program (rows M π y f) u)).1
    (keys (Stopped.program (rows M π y f) u)).2 h s j hj
  rw [hT] at hen
  refine ⟨hen, ?_, ?_⟩
  · exact congrArg (fun p : X × Z ↦ p.1)
      (congrFun hm ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩)
  · exact congrFun hc ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩

/-- **The frozen register holds every read of every canonical input** under the frozen functions,
at every sample `t`. -/
theorem frozen_heldBy_honest (hf : Function.Injective (capAt M π y f)) {h : Z → X}
    {k k' : X → Z} {t : SpongeKeys X Z} (hw : (h, k, k') = overwrite (frozen M π y f) t)
    (s : Position) : ∀ e ∈ spongeReads π h k k' (bl M y s), e.HeldBy (frozen M π y f).toDbs := by
  have vh : ∀ z v, (frozen M π y f).1 z = some v → h z = v := by
    intro z v hz
    rw [show h = (overwrite (frozen M π y f) t).1 from congrArg (fun p : SpongeKeys X Z ↦ p.1) hw]
    simp [overwrite, hz]
  have vk : ∀ x v, (frozen M π y f).2.1 x = some v → k x = v := by
    intro x v hx
    rw [show k = (overwrite (frozen M π y f) t).2.1 from
      congrArg (fun p : SpongeKeys X Z ↦ p.2.1) hw]
    simp [overwrite, hx]
  have vk' : ∀ x v, (frozen M π y f).2.2 x = some v → k' x = v := by
    intro x v hx
    rw [show k' = (overwrite (frozen M π y f) t).2.2 from
      congrArg (fun p : SpongeKeys X Z ↦ p.2.2) hw]
    simp [overwrite, hx]
  intro e he
  obtain ⟨j, hj, he⟩ := (mem_spongeReads π h k k').1 he
  rw [length_bl] at hj
  obtain ⟨hen, hmid, hcap⟩ := honest_round hf hw s j hj
  rw [hen] at he
  let r : Round := ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩
  simp only [roundCells, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · have ha : (frozen M π y f).2.1 (entr M π k k' y s j).1 = some (f (.inl (xp M y r))) := by
      rw [entr_fst]
      exact program_k π M y f r
    exact ha.trans (congrArg some (vk _ _ ha).symm)
  · have ha : (frozen M π y f).2.2 (mid π k (entr M π k k' y s j)).1 =
        some (f (.inr (midAt M π y f r).1)) := by
      rw [hmid]
      exact program_k' π M y f r
    exact ha.trans (congrArg some (vk' _ _ ha).symm)
  · have ha : (frozen M π y f).1 (cap π k k' (entr M π k k' y s j)) =
        some (y r - (midAt M π y f r).1) := by
      rw [hcap]
      exact program_h π M y f hf r
    exact ha.trans (congrArg some (vh _ _ ha).symm)

/-- The union holds every cell of its hardwired register. -/
theorem extendsAll_toDbs_union (F D : DbReg X Z) : ExtendsAll (union F D) F.toDbs :=
  ⟨⟨fun x a hx ↦ by
      show (F.2.1 x).or (D.2.1 x) = some a
      simp [show F.2.1 x = some a from hx],
    fun x a hx ↦ by
      show (F.2.2 x).or (D.2.2 x) = some a
      simp [show F.2.2 x = some a from hx]⟩,
    fun z w hz ↦ by
      show (F.1 z).or (D.1 z) = some w
      simp [show F.1 z = some w from hz]⟩

/-- The honest rounds are held by `union F D` for every live `D`. -/
theorem agreesRounds_honest (hf : Function.Injective (capAt M π y f)) {h : Z → X}
    {k k' : X → Z} {t : SpongeKeys X Z} (hw : (h, k, k') = overwrite (frozen M π y f) t)
    (s : Position) (D : DbReg X Z) :
    AgreesRounds π h k k' (union (frozen M π y f) D) (bl M y s) ∧
      (union (frozen M π y f) D).h (absorb (spongePerm (h, k, k') π) (bl M y s)).2 =
        some (h (absorb (spongePerm (h, k, k') π) (bl M y s)).2) := by
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' fun e he ↦
    heldBy_of_extendsAll (extendsAll_toDbs_union _ D) (frozen_heldBy_honest hf hw s e he)
  exact ⟨hag, hh (bl_ne_nil M y s)⟩

/-- **The honest tail reaches the last coordinate in `union F D`**, for every live `D`. -/
theorem frozen_reaches_honTail (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    (s : Position) (D : DbReg X Z) :
    Reaches π (union (frozen M π y f) D) id (honTail M y s) (y (lastR s)) := by
  obtain ⟨h, k, k', hw⟩ : ∃ h k k', (h, k, k') = overwrite (frozen M π y f) t := ⟨_, _, _, rfl⟩
  have hT := tab_of_frozen hf hw
  obtain ⟨hag, hh⟩ := agreesRounds_honest hf hw s D
  have r := reaches_of_agrees π h k k' (out := id) (bl_ne_nil M y s) hag hh
  rw [absorbTail_bl M hT s] at r
  have e := spongeHash_bl M π k k' h s
  rw [hT] at e
  rw [e] at r
  exact r

/-- **The honest tail already reaches its label's 160 bits in `union F D`** at an internal
position: a label target at the honest tail is hit by the frozen register. -/
theorem reaches_honTail_label (hf : Function.Injective (capAt M π y f)) {s : Position}
    (hs : M.ovr s = none) (D : DbReg X Z) :
    Reaches π (union (frozen M π y f) D) truncate160 (honTail M y s) (tgt160 (lab M y s)) := by
  obtain ⟨z, xi, w, hht, hw, he⟩ := frozen_reaches_honTail (π := π) (M := M) (y := y) hf 0 s D
  have hl : lab M y s = out256 (y (lastR s)) := by simp only [lab, hs]; rfl
  refine ⟨z, xi, w, hht, hw, ?_⟩
  rw [← truncate160_eq_tgt160 (x := y (lastR s)) (v := lab M y s) (by rw [hl]), he]
  rfl

/-- **Do not target the honest tail**: with a shadow target at the honest tail of an internal
position equal to its label's 160 bits, every state is in the shadow event. -/
theorem mem_shadowBad_of_honest_target (hf : Function.Injective (capAt M π y f)) {s : Position}
    (hs : M.ovr s = none) (hF : dbGrade (frozen M π y f) ≤ N)
    {tgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)} {m : Mem}
    (ht : tgt (frozen M π y f) m (honTail M y s) = some (tgt160 (lab M y s)))
    (D W : DbReg X Z) : (D, W, m) ∈ shadowBad π N (frozen M π y f) tgt covTail d :=
  mem_shadowBad_of_struct (Sub.refl _) (noContact_self _ D) hF ht (reaches_honTail_label hf hs D)

/-- **A physical reach of the honest tail gives the last coordinate**, for `W ⊆ F` and no
contact. -/
theorem eq_of_reaches_honTail (hf : Function.Injective (capAt M π y f)) {W D : DbReg X Z}
    (hs : Sub W (frozen M π y f)) (hc : NoContact (frozen M π y f) W D) {s : Position}
    {v : Bits 160} (hr : Reaches π (union W D) truncate160 (honTail M y s) v) :
    v = truncate160 (y (lastR s)) :=
  Reaches.eq_of_reaches (extendsAll_union_of_sub hs hc) hr (frozen_reaches_honTail hf 0 s D)

/-- **Every physical structural row hit**, for `W ⊆ F` and no contact: a shadow hit of
`graphTgt`, or the honest tail with the coordinate event `truncate160 (y (lastR s)) = tgt160 (lab
M y s)` (automatic at internal positions, a fixed target at surrogates). -/
theorem structHit_cases_frozen (hf : Function.Injective (capAt M π y f)) {W D : DbReg X Z}
    {m : Mem} (hs : Sub W (frozen M π y f)) (hc : NoContact (frozen M π y f) W D)
    (hF : dbGrade (frozen M π y f) ≤ N) {s : Position} {t : List X}
    (hh : StructHit π M y (union W D) s t) (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N (frozen M π y f) (fun _ _ ↦ graphTgt M y) covTail d ∨
      (t = honTail M y s ∧ truncate160 (y (lastR s)) = tgt160 (lab M y s)) := by
  rcases structHit_cases hs hc hF hh W' with h | rfl
  · exact .inl h
  · exact .inr ⟨rfl, (eq_of_reaches_honTail hf hs hc hh.2.2).symm⟩

/-! ## Missing rows: no phantom honest reach -/

/-- **`W` misses a frozen row of the honest path of `s`**: the `k` or `k'` row of one of its
rounds, or the `h` row of its last round. -/
def RowsMissing (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)
    (W : DbReg X Z) (s : Position) : Prop :=
  (∃ r : Round, r.1.1 = s ∧ (W.2.1 (xp M y r) = none ∨ W.2.2 (midAt M π y f r).1 = none)) ∨
    W.1 (capAt M π y f (lastR s)) = none

/-- **No phantom honest reach**: if `W ⊆ F` misses a frozen row of the honest path of `s` and the
live databases have no contact with `F \ W`, the honest tail reaches nothing physically. -/
theorem not_reaches_honTail_of_missing (hf : Function.Injective (capAt M π y f))
    {W D : DbReg X Z} (hs : Sub W (frozen M π y f)) (hc : NoContact (frozen M π y f) W D)
    {s : Position} (hmiss : RowsMissing M π y f W s) {Y : Type} (out : X → Y) (v : Y) :
    ¬Reaches π (union W D) out (honTail M y s) v := by
  intro hr
  have hE := extendsAll_union_of_sub hs hc
  obtain ⟨h, k, k', hw⟩ : ∃ h k k', (h, k, k') = overwrite (frozen M π y f) 0 :=
    ⟨_, _, _, rfl⟩
  have hT := tab_of_frozen hf hw
  obtain ⟨hag, hh⟩ := agreesRounds_honest hf hw s D
  have hbl := absorbTail_bl M hT s
  obtain ⟨z, xi, w, hht, hzw, -⟩ := hr
  have htail := hht.isTail
  rcases hmiss with ⟨⟨⟨s', j⟩, hj⟩, rs, hk | hk'⟩ | hcap
  · dsimp only at rs
    subst rs
    have hF : (frozen M π y f).2.1 (xp M y ⟨(s', j), hj⟩) ≠ none := by
      rw [program_k π M y f ⟨(s', j), hj⟩]
      exact Option.some_ne_none _
    have hmem : xp M y ⟨(s', j), hj⟩ ∈ honTail M y s' :=
      List.mem_map.2 ⟨j.val, List.mem_range.2 hj, rfl⟩
    exact IsTail.k_ne_none htail _ hmem (union_k_eq_none_of_hidden hc hk hF)
  · dsimp only at rs
    subst rs
    have hF : (frozen M π y f).2.2 (midAt M π y f ⟨(s', j), hj⟩).1 ≠ none := by
      rw [program_k' π M y f ⟨(s', j), hj⟩]
      exact Option.some_ne_none _
    have hl : j.val < (bl M y s').length := by rw [length_bl]; exact hj
    obtain ⟨hen, hmid, -⟩ := honest_round hf hw s' j.val hj
    have hsplit := absorbTail_split (spongePerm (h, k, k') π) hl
    rw [hbl] at hsplit
    rw [hsplit] at htail
    have hV := isTail_absorbTail π h k k' (agreesRounds_take hag j.val)
    have ha := ((agreesRounds_iff π h k k').1 hag j.val hl).1
    obtain ⟨-, b, hb⟩ := IsTail.forced_rows hE.1 htail hV ha
      (xi := (mid π k (enter (spongePerm (h, k, k') π) (bl M y s') j.val)).1)
      (zi := (mid π k (enter (spongePerm (h, k, k') π) (bl M y s') j.val)).2) rfl
    rw [hen, hmid] at hb
    have e := union_k'_eq_none_of_hidden hc hk' hF
    change (hwView W D).2.2 _ = some b at hb
    rw [e] at hb
    cases hb
  · have hF : (frozen M π y f).1 (capAt M π y f (lastR s)) ≠ none := by
      rw [program_h π M y f hf (lastR s)]
      exact Option.some_ne_none _
    have hV := isTail_absorbTail π h k k' hag
    rw [hbl] at hV
    obtain rfl := (htail.mono hE.1).unique hV
    have hn := nBlk_pos s
    have hl : nBlk s - 1 < (bl M y s).length := by rw [length_bl]; omega
    have htake : (bl M y s).take (nBlk s - 1 + 1) = bl M y s :=
      List.take_of_length_le (by rw [length_bl]; omega)
    have habs := absorb_take_succ_eq π h k k' hl
    rw [htake] at habs
    obtain ⟨hen, -, hcp⟩ := honest_round hf hw s (nBlk s - 1) (by omega)
    rw [habs, hen, hcp] at hzw
    have e := union_h_eq_none_of_hidden hc hcap hF
    change (hwView W D).1 (capAt M π y f (lastR s)) = some w at hzw
    rw [e] at hzw
    cases hzw

/-- At the full frozen register no row is missing. -/
theorem not_rowsMissing_frozen (hf : Function.Injective (capAt M π y f)) (s : Position) :
    ¬RowsMissing M π y f (frozen M π y f) s := by
  rintro (⟨r, -, hk | hk'⟩ | hcap)
  · rw [program_k π M y f r] at hk
    cases hk
  · rw [program_k' π M y f r] at hk'
    cases hk'
  · rw [program_h π M y f hf (lastR s)] at hcap
    cases hcap

/-! ## The explicit extension of `graphTgt` -/

/-- **The extended physical target**: `graphTgt`, and also the honest tail of `s` when `W` misses a
frozen row of its path. -/
noncomputable def graphTgtExt (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)
    (W : DbReg X Z) (t : List X) : Option (Bits 160) :=
  (slotOf t).bind fun s ↦
    @ite _ (t.length = nBlk s ∧ (t ≠ honTail M y s ∨ RowsMissing M π y f W s))
      (Classical.propDecidable _) (some (tgt160 (lab M y s))) none

theorem graphTgtExt_eq_some_iff {W : DbReg X Z} {t : List X} {v : Bits 160} :
    graphTgtExt M π y f W t = some v ↔ ∃ s, slotOf t = some s ∧ t.length = nBlk s ∧
      (t ≠ honTail M y s ∨ RowsMissing M π y f W s) ∧ v = tgt160 (lab M y s) := by
  unfold graphTgtExt
  rw [Option.bind_eq_some_iff]
  refine exists_congr fun s ↦ and_congr Iff.rfl ?_
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e ↦ ⟨h.1, h.2, e.symm⟩, fun e ↦ e.2.2.symm⟩
  · exact ⟨(fun e ↦ by cases e), fun e ↦ absurd ⟨e.1, e.2.1⟩ h⟩

/-- The extension contains `graphTgt`, at every `W`. -/
theorem graphTgtExt_of_graphTgt {W : DbReg X Z} {t : List X} {v : Bits 160}
    (h : graphTgt M y t = some v) : graphTgtExt M π y f W t = some v := by
  obtain ⟨s, hs, hl, hne, rfl⟩ := graphTgt_eq_some_iff.1 h
  exact graphTgtExt_eq_some_iff.2 ⟨s, hs, hl, .inl hne, rfl⟩

/-- **At the full frozen register the extension is `graphTgt`**: no label target already hit by
`F` is added. -/
theorem graphTgtExt_frozen (hf : Function.Injective (capAt M π y f)) :
    graphTgtExt M π y f (frozen M π y f) = graphTgt M y := by
  funext t
  rcases hv : graphTgt M y t with _ | v
  · rcases hx : graphTgtExt M π y f (frozen M π y f) t with _ | v
    · rfl
    · obtain ⟨s, hs, hl, hne | hm, rfl⟩ := graphTgtExt_eq_some_iff.1 hx
      · rw [graphTgt_eq_some_iff.2 ⟨s, hs, hl, hne, rfl⟩] at hv
        cases hv
      · exact absurd hm (not_rowsMissing_frozen hf s)
  · exact graphTgtExt_of_graphTgt hv

/-- **The physical event of the extended target lies in the shadow event of `graphTgt`**: for
`W ⊆ F` with no contact, `dbGrade F ≤ N` and the coverage tails of `W` among those of `F`, at every
actual `W'`. A canonical input whose frozen rows `W` misses does not reach physically, so the
extension adds no hit. -/
theorem mem_shadowBad_of_ext (hf : Function.Injective (capAt M π y f)) {W D : DbReg X Z}
    {m : Mem} (hs : Sub W (frozen M π y f)) (hc : NoContact (frozen M π y f) W D)
    (hF : dbGrade (frozen M π y f) ≤ N)
    (hcov : ∀ t, covTail W m t = true → covTail (frozen M π y f) m t = true)
    (h : (D, W, m) ∈ qrpmBad π N (fun W _ ↦ graphTgtExt M π y f W) covTail d) (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N (frozen M π y f) (fun _ _ ↦ graphTgt M y) covTail d := by
  have hE := extendsAll_union_of_sub hs hc
  rcases h with ⟨-, hb | ⟨t, v, ht, hr⟩⟩ | ⟨-, h⟩
  · exact .inl ⟨hF, .inl fun hg ↦ hb (hg.of_extendsAll hE)⟩
  · obtain ⟨s, hs', hl, hne, rfl⟩ := graphTgtExt_eq_some_iff.1 ht
    by_cases hh : t = honTail M y s
    · rcases hne with hne | hm
      · exact absurd hh hne
      · subst hh
        exact absurd hr (not_reaches_honTail_of_missing hf hs hc hm _ _)
    · exact mem_shadowBad_of_struct hs hc hF (graphTgt_eq_some_iff.2 ⟨s, hs', hl, hh, rfl⟩) hr
  · exact .inr ⟨hF, targetBad_transfer hE (covTgt_mono hcov) h⟩

end frozen

end leanSphincs.QuantumGame.Qrpm.Shadow

end
