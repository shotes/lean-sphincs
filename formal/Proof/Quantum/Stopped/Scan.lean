module

public import Proof.Quantum.Stopped.Basic

/-!
# Deterministic stopped scans

Generic laws for the full trial transcript `grindR` and for `program`, which overwrites a
function exactly on the cells a transcript records.

* Shape: the visited keys are the prefix of the candidate list ending at the first landing
  (`keys_grindR`, `keys_grindR_prefix`); either the scan lands after an exactly rejected
  prefix and leaves the suffix unread (`grindR_land`), or it rejects every candidate
  (`grindR_exhaust`); `grindR_land_or_exhaust` is the dichotomy.
* Programming a transcript recorded against `f` back over `f` is the identity
  (`program_grindR_self`), even when candidates repeat; on every visited cell the
  programmed value is the read value (`program_grindR_of_mem`), off the visited cells it is
  the background (`program_of_not_mem`).
* Re-grinding a programmed runtime reproduces the transcript (`grindR_program`,
  `grindR_regrind_consistent`); programming disjoint transcripts commutes and persists
  (`program_comm`, `program_update`, `program_append`).
* Every cell before the landing is visited with its real value and rejected, so no
  programming of the transcript can make it land (`pred_rejected`, `window_pred_rejected`).
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

variable {D Y V : Type}

section Grind

variable (hit : Y → Bool) (read : D → Y)

/-- Index of the first landing candidate; equals `ds.length` on exhaustion. -/
abbrev firstHit (ds : List D) : ℕ := ds.findIdx fun d ↦ hit (read d)

theorem grindR_cons (d : D) (ds : List D) :
    grindR hit read (d :: ds) =
      (d, read d) :: if hit (read d) then [] else grindR hit read ds := rfl

theorem grindR_cons_of_hit {d : D} (h : hit (read d) = true) (ds : List D) :
    grindR hit read (d :: ds) = [(d, read d)] := by
  simp [grindR, h]

theorem grindR_cons_of_miss {d : D} (h : hit (read d) = false) (ds : List D) :
    grindR hit read (d :: ds) = (d, read d) :: grindR hit read ds := by
  simp [grindR, h]

/-- Exact shape of the transcript: every candidate up to and including the first landing. -/
theorem grindR_eq_take (ds : List D) :
    grindR hit read ds = (ds.take (firstHit hit read ds + 1)).map fun d ↦ (d, read d) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases h : hit (read d)
    · rw [grindR_cons_of_miss hit read h, ih]
      simp [firstHit, List.findIdx_cons, h]
    · rw [grindR_cons_of_hit hit read h]
      simp [firstHit, List.findIdx_cons, h]

/-- The visited keys. -/
theorem keys_grindR (ds : List D) :
    (grindR hit read ds).map Prod.fst = ds.take (firstHit hit read ds + 1) := by
  rw [grindR_eq_take]
  simp [Function.comp_def]

/-- The visited keys are a prefix of the candidates. -/
theorem keys_grindR_prefix (ds : List D) : (grindR hit read ds).map Prod.fst <+: ds := by
  rw [keys_grindR]
  exact List.take_prefix _ _

theorem length_grindR (ds : List D) :
    (grindR hit read ds).length = min (firstHit hit read ds + 1) ds.length := by
  simp [grindR_eq_take]

theorem length_grindR_le (ds : List D) : (grindR hit read ds).length ≤ ds.length := by
  rw [length_grindR]
  exact Nat.min_le_right _ _

/-- Every recorded value is the read value at its key. -/
theorem snd_of_mem_grindR {ds : List D} {p : D × Y} (h : p ∈ grindR hit read ds) :
    p.2 = read p.1 := by
  rw [grindR_eq_take] at h
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
  rfl

theorem mem_grindR {ds : List D} {d : D} (h : d ∈ (grindR hit read ds).map Prod.fst) :
    (d, read d) ∈ grindR hit read ds := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  have := snd_of_mem_grindR hit read hp
  obtain ⟨a, b⟩ := p
  simp only at this
  simpa [this] using hp

theorem getElem?_grindR (ds : List D) {i : ℕ} (hi : i ≤ firstHit hit read ds) :
    (grindR hit read ds)[i]? = ds[i]?.map fun d ↦ (d, read d) := by
  rw [grindR_eq_take, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega)]

/-- Candidates strictly before the first landing are rejected. -/
theorem miss_of_lt_firstHit {ds : List D} {i : ℕ} (hi : i < ds.length)
    (hk : i < firstHit hit read ds) : hit (read ds[i]) = false :=
  List.not_of_lt_findIdx hk

/-- A rejected prefix is recorded cell by cell and the scan continues. -/
theorem grindR_append_of_miss {pre : List D} (h : ∀ x ∈ pre, hit (read x) = false)
    (ds : List D) :
    grindR hit read (pre ++ ds) = pre.map (fun x ↦ (x, read x)) ++ grindR hit read ds := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    rw [List.forall_mem_cons] at h
    rw [List.cons_append, grindR_cons_of_miss hit read h.1, ih h.2]
    rfl

/-- First success after an exactly rejected prefix: the suffix is never read. -/
theorem grindR_land {pre suf : List D} {d : D} (hpre : ∀ x ∈ pre, hit (read x) = false)
    (hd : hit (read d) = true) :
    grindR hit read (pre ++ d :: suf) = (pre ++ [d]).map fun x ↦ (x, read x) := by
  rw [grindR_append_of_miss hit read hpre, grindR_cons_of_hit hit read hd]
  simp

/-- Exhaustive failure records every candidate, including the last rejection. -/
theorem grindR_exhaust {ds : List D} (h : ∀ x ∈ ds, hit (read x) = false) :
    grindR hit read ds = ds.map fun x ↦ (x, read x) := by
  simpa [grindR] using grindR_append_of_miss hit read h []

/-- The accepted cell is the first landing candidate with its read value. -/
theorem accepted_grindR (ds : List D) :
    accepted hit (grindR hit read ds) =
      (ds.find? fun d ↦ hit (read d)).map fun d ↦ (d, read d) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases h : hit (read d)
    · rw [grindR_cons_of_miss hit read h, List.find?_cons, h]
      simpa [accepted, h] using ih
    · rw [grindR_cons_of_hit hit read h, List.find?_cons, h]
      simp [accepted, h]

theorem kept_grindR (view : Y → V) (ds : List D) :
    kept hit view (grindR hit read ds) =
      (ds.find? fun d ↦ hit (read d)).map fun d ↦ view (read d) := by
  simp [kept, accepted_grindR, Option.map_map, Function.comp_def]

theorem accepted_grindR_eq_none_iff (ds : List D) :
    accepted hit (grindR hit read ds) = none ↔ ∀ x ∈ ds, hit (read x) = false := by
  simp [accepted_grindR]

theorem accepted_grindR_eq_some_iff (ds : List D) (p : D × Y) :
    accepted hit (grindR hit read ds) = some p ↔
      ∃ pre suf, ds = pre ++ p.1 :: suf ∧ (∀ x ∈ pre, hit (read x) = false) ∧
        hit (read p.1) = true ∧ p.2 = read p.1 := by
  obtain ⟨d, y⟩ := p
  rw [accepted_grindR, Option.map_eq_some_iff]
  constructor
  · rintro ⟨d', hf, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hd, pre, suf, rfl, hpre⟩ := List.find?_eq_some_iff_append.1 hf
    exact ⟨pre, suf, rfl, fun x hx ↦ by simpa using hpre x hx, hd, rfl⟩
  · rintro ⟨pre, suf, rfl, hpre, hd, hy⟩
    simp only at hd hy
    subst hy
    exact ⟨d, List.find?_eq_some_iff_append.2 ⟨hd, pre, suf, rfl, fun x hx ↦ by simp [hpre x hx]⟩,
      rfl⟩

/-- Either first success after an exactly rejected prefix with unread suffix, or exhaustive
failure. -/
theorem grindR_land_or_exhaust (ds : List D) :
    (∃ pre d suf, ds = pre ++ d :: suf ∧ (∀ x ∈ pre, hit (read x) = false) ∧
        hit (read d) = true ∧
        grindR hit read ds = (pre ++ [d]).map (fun x ↦ (x, read x)) ∧
        accepted hit (grindR hit read ds) = some (d, read d)) ∨
      ((∀ x ∈ ds, hit (read x) = false) ∧
        grindR hit read ds = ds.map (fun x ↦ (x, read x)) ∧
        accepted hit (grindR hit read ds) = none) := by
  cases hf : ds.find? fun d ↦ hit (read d) with
  | none =>
    have h : ∀ x ∈ ds, hit (read x) = false := by simpa using hf
    exact Or.inr ⟨h, grindR_exhaust hit read h, (accepted_grindR_eq_none_iff hit read ds).2 h⟩
  | some d =>
    obtain ⟨hd, pre, suf, rfl, hpre⟩ := List.find?_eq_some_iff_append.1 hf
    have hpre' : ∀ x ∈ pre, hit (read x) = false := fun x hx ↦ by simpa using hpre x hx
    exact Or.inl ⟨pre, d, suf, rfl, hpre', hd, grindR_land hit read hpre' hd,
      by rw [accepted_grindR, hf]; rfl⟩

theorem nodup_keys_grindR {ds : List D} (h : ds.Nodup) :
    ((grindR hit read ds).map Prod.fst).Nodup := by
  rw [keys_grindR]
  exact (List.take_sublist _ _).nodup h

theorem nodup_grindR {ds : List D} (h : ds.Nodup) : (grindR hit read ds).Nodup :=
  (nodup_keys_grindR hit read h).of_map _

/-- The scan depends only on the runtime at the cells it visits. -/
theorem grindR_eq_of_agree {g : D → Y} {ds : List D}
    (h : ∀ d ∈ (grindR hit read ds).map Prod.fst, g d = read d) :
    grindR hit g ds = grindR hit read ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : g d = read d := h d (List.mem_cons_self ..)
    rw [grindR_cons, grindR_cons, hd]
    split
    · rfl
    · rename_i hm
      rw [ih fun x hx ↦ h x (by rw [grindR_cons, ite_eq_right hm]; exact List.mem_cons_of_mem _ hx)]

end Grind

section Program

variable [DecidableEq D]

theorem program_apply (tr : List (D × Y)) (f : D → Y) (d : D) :
    program tr f d = (tr.lookup d).getD (f d) := rfl

@[simp] theorem program_nil (f : D → Y) : program [] f = f := rfl

theorem program_cons (a : D) (b : Y) (tr : List (D × Y)) (f : D → Y) (d : D) :
    program ((a, b) :: tr) f d = if d = a then b else program tr f d := by
  by_cases h : d = a
  · subst h
    simp [program]
  · simp [program, List.lookup_cons, beq_false_of_ne h, h]

/-- Off the transcript keys the background is untouched. -/
theorem program_of_not_mem {tr : List (D × Y)} {d : D} (h : d ∉ tr.map Prod.fst)
    (f : D → Y) : program tr f d = f d := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    obtain ⟨a, b⟩ := p
    have had : d ≠ a := fun e ↦ h (by simp [e])
    rw [program_cons, ite_eq_right had]
    exact ih fun hm ↦ h (List.mem_cons_of_mem _ hm)

/-- On the keys of a transcript consistent with `g`, the programmed value is `g`. -/
theorem program_of_mem {g : D → Y} {tr : List (D × Y)} (hg : ∀ p ∈ tr, p.2 = g p.1) {d : D}
    (h : d ∈ tr.map Prod.fst) (f : D → Y) : program tr f d = g d := by
  induction tr with
  | nil => simp at h
  | cons p tr ih =>
    obtain ⟨a, b⟩ := p
    rw [program_cons]
    split
    · rename_i hda
      subst hda
      exact hg _ (List.mem_cons_self ..)
    · rename_i hda
      have h' : d ∈ tr.map Prod.fst := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e hda
        · exact e
      exact ih (fun q hq ↦ hg q (List.mem_cons_of_mem _ hq)) h'

/-- On the transcript keys the programmed value does not depend on the background. -/
theorem program_congr_of_mem {tr : List (D × Y)} {d : D} (h : d ∈ tr.map Prod.fst)
    (f g : D → Y) : program tr f d = program tr g d := by
  induction tr with
  | nil => simp at h
  | cons p tr ih =>
    obtain ⟨a, b⟩ := p
    rw [program_cons, program_cons]
    split
    · rfl
    · rename_i hda
      rcases List.mem_cons.1 h with e | e
      · exact absurd e hda
      · exact ih e

/-- On a transcript key the programmed value is a recorded value at that key. -/
theorem exists_mem_program {tr : List (D × Y)} {d : D} (h : d ∈ tr.map Prod.fst) :
    ∃ y, (d, y) ∈ tr ∧ ∀ f : D → Y, program tr f d = y := by
  induction tr with
  | nil => simp at h
  | cons p tr ih =>
    obtain ⟨a, b⟩ := p
    by_cases hda : d = a
    · subst hda
      exact ⟨b, List.mem_cons_self .., fun f ↦ by rw [program_cons, ite_eq_left rfl]⟩
    · have h' : d ∈ tr.map Prod.fst := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e hda
        · exact e
      obtain ⟨y, hy, hf⟩ := ih h'
      exact ⟨y, List.mem_cons_of_mem _ hy, fun f ↦ by rw [program_cons, ite_eq_right hda, hf]⟩

/-- Programming a transcript consistent with the background is the identity. -/
theorem program_eq_self {f : D → Y} {tr : List (D × Y)} (hf : ∀ p ∈ tr, p.2 = f p.1) :
    program tr f = f := by
  funext d
  by_cases h : d ∈ tr.map Prod.fst
  · exact program_of_mem hf h f
  · exact program_of_not_mem h f

theorem program_append (tr₁ tr₂ : List (D × Y)) (f : D → Y) :
    program (tr₁ ++ tr₂) f = program tr₁ (program tr₂ f) := by
  funext d
  induction tr₁ with
  | nil => rfl
  | cons p tr₁ ih =>
    obtain ⟨a, b⟩ := p
    rw [List.cons_append, program_cons, program_cons, ih]

/-- Programming transcripts with disjoint keys commutes. -/
theorem program_comm {tr₁ tr₂ : List (D × Y)}
    (h : ∀ d ∈ tr₁.map Prod.fst, d ∉ tr₂.map Prod.fst) (f : D → Y) :
    program tr₂ (program tr₁ f) = program tr₁ (program tr₂ f) := by
  funext d
  by_cases h₁ : d ∈ tr₁.map Prod.fst
  · rw [program_of_not_mem (h d h₁)]
    exact program_congr_of_mem h₁ _ _
  · rw [program_of_not_mem h₁]
    by_cases h₂ : d ∈ tr₂.map Prod.fst
    · exact program_congr_of_mem h₂ _ _
    · rw [program_of_not_mem h₂, program_of_not_mem h₂, program_of_not_mem h₁]

/-- A background update off the transcript keys persists through programming. -/
theorem program_update {tr : List (D × Y)} {x : D} (hx : x ∉ tr.map Prod.fst) (f : D → Y)
    (v : Y) : program tr (Function.update f x v) = Function.update (program tr f) x v := by
  funext d
  by_cases hdx : d = x
  · subst hdx
    rw [program_of_not_mem hx, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hdx]
    by_cases hd : d ∈ tr.map Prod.fst
    · exact program_congr_of_mem hd _ _
    · rw [program_of_not_mem hd, program_of_not_mem hd, Function.update_of_ne hdx]

variable (hit : Y → Bool) (read : D → Y)

/-- At every visited cell the programmed value is the value actually read. -/
theorem program_grindR_of_mem {ds : List D} {d : D}
    (hd : d ∈ (grindR hit read ds).map Prod.fst) (u : D → Y) :
    program (grindR hit read ds) u d = read d :=
  program_of_mem (fun _ hp ↦ snd_of_mem_grindR hit read hp) hd u

/-- Programming a transcript back over the runtime it was read from changes nothing; no
`Nodup` hypothesis is needed. -/
theorem program_grindR_self (ds : List D) : program (grindR hit read ds) read = read :=
  program_eq_self fun _ hp ↦ snd_of_mem_grindR hit read hp

/-- Re-grinding the programmed runtime reproduces the transcript, whatever the background. -/
theorem grindR_program (ds : List D) (u : D → Y) :
    grindR hit (program (grindR hit read ds) u) ds = grindR hit read ds :=
  grindR_eq_of_agree hit read fun _ hd ↦ program_grindR_of_mem hit read hd u

/-- Re-grinding persists through any later programming consistent with the runtime,
in particular through disjoint later transcripts. -/
theorem grindR_regrind_consistent (ds : List D) (u : D → Y) {tr : List (D × Y)}
    (htr : ∀ p ∈ tr, p.1 ∈ (grindR hit read ds).map Prod.fst → p.2 = read p.1) :
    grindR hit (program tr (program (grindR hit read ds) u)) ds = grindR hit read ds := by
  refine grindR_eq_of_agree hit read fun d hd ↦ ?_
  by_cases h : d ∈ tr.map Prod.fst
  · obtain ⟨y, hy, hprog⟩ := exists_mem_program h
    rw [hprog]
    exact htr _ hy hd
  · rw [program_of_not_mem h, program_grindR_of_mem hit read hd]

/-- Exact predecessor consistency: every candidate before the first landing is recorded with
its real value and rejected, so programming the transcript over any background keeps it
rejected. -/
theorem pred_rejected {ds : List D} {i : ℕ} (hi : i < ds.length)
    (hk : i < firstHit hit read ds) (u : D → Y) :
    (ds[i], read ds[i]) ∈ grindR hit read ds ∧ hit (read ds[i]) = false ∧
      program (grindR hit read ds) u ds[i] = read ds[i] := by
  have hmem : ds[i] ∈ (grindR hit read ds).map Prod.fst := by
    rw [keys_grindR]
    exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  exact ⟨mem_grindR hit read hmem, miss_of_lt_firstHit hit read hi hk,
    program_grindR_of_mem hit read hmem u⟩

end Program

section Window

variable (addr : Base → D)

@[simp] theorem length_window (b : Base) (L : ℕ) : (window addr b L).length = L := by
  simp [window]

theorem getElem_window (b : Base) (L : ℕ) {i : ℕ} (hi : i < (window addr b L).length) :
    (window addr b L)[i] = addr (b + BitVec.ofNat 160 i) := by
  simp [window]

@[simp] theorem window_zero (b : Base) : window addr b 0 = [] := rfl

/-- Consecutive addresses: the scan advances by one, wrapping modulo `2^160`. -/
theorem window_succ (b : Base) (L : ℕ) :
    window addr b (L + 1) = addr b :: window addr (b + 1) L := by
  simp only [window, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, BitVec.ofNat_add, Nat.succ_eq_add_one]
    congr 1
    rw [add_comm (BitVec.ofNat 160 i), ← add_assoc]
    rfl

/-- Windows shorter than the whole address space have distinct cells. -/
theorem window_nodup {addr : Base → D} (haddr : Function.Injective addr) (b : Base) {L : ℕ}
    (hL : L ≤ 2 ^ 160) : (window addr b L).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj e ↦ ?_) List.nodup_range
  have e' := congrArg BitVec.toNat (add_left_cancel (haddr e))
  rw [List.mem_range] at hi hj
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hL),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj hL)] at e'

/-- The `L = 1` scan reads exactly its base cell. -/
theorem grindR_window_one (hit : Y → Bool) (read : D → Y) (b : Base) :
    grindR hit read (window addr b 1) = [(addr b, read (addr b))] := by
  rw [window_succ, window_zero]
  cases h : hit (read (addr b))
  · rw [grindR_cons_of_miss hit read h]; rfl
  · rw [grindR_cons_of_hit hit read h]

/-- The predecessor in `Base` of a landing cell after at least one rejection was visited,
recorded with its real value and rejected; programming the transcript keeps it rejected. -/
theorem window_pred_rejected [DecidableEq D] (hit : Y → Bool) (read : D → Y) (b : Base)
    {L k : ℕ} (hk : k < L) (hland : firstHit hit read (window addr b L) = k + 1) (u : D → Y) :
    (addr (b + BitVec.ofNat 160 (k + 1) - 1), read (addr (b + BitVec.ofNat 160 (k + 1) - 1)))
        ∈ grindR hit read (window addr b L) ∧
      hit (read (addr (b + BitVec.ofNat 160 (k + 1) - 1))) = false ∧
      program (grindR hit read (window addr b L)) u (addr (b + BitVec.ofNat 160 (k + 1) - 1)) =
        read (addr (b + BitVec.ofNat 160 (k + 1) - 1)) := by
  have hb : b + BitVec.ofNat 160 (k + 1) - 1 = b + BitVec.ofNat 160 k := by
    rw [BitVec.ofNat_add, ← add_assoc]
    exact add_sub_cancel_right _ _
  have := pred_rejected hit read (ds := window addr b L) (i := k) (by simpa using hk)
    (by omega) u
  rw [getElem_window] at this
  rwa [hb]

end Window

end leanSphincs.QuantumGame.Stopped
