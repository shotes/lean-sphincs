module

public import Proof.Quantum.StaticWave.Journal
public import Proof.Quantum.Multi.Budgets
public import Proof.Quantum.Multi.Memo

@[expose] public section

/-!
# One journal per user, one tagged memo

On a committed sector the book carries one scalar `Journal` per user, the chronological tagged
log of all attempts and the tagged memo `Key n → Option Word`. A first request of `(u, m)`
appends one page to `u`'s journal only (`pushAt`); a repeat appends the real response to the log
and leaves the journals unchanged.

* `Fitsₙ`: the scalar `Journal.Fits` at every user, against `u`'s projected log `localLog u l`
  and `u`'s slice of the memo `memoAt t u`. The log (all attempts) is distinct from the pages
  (one per distinct key).
* `fitsₙ_start`, `Fitsₙ.push`, `Fitsₙ.reuse`: the start, a first request, a repeat; other users'
  journals, logs and memos are untouched.
* `Fitsₙ.word`, `Fitsₙ.used`: the memo records exactly the page words, at every user.
* `seenₙ_pushAt`, `sum_seenₙ_pushAt`: the disclosures grow only at the requested user, and the
  pooled disclosures by that page's feed.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Spec Private Stopped StaticWave StaticWave.GraphSigner Security QuantumBridge Concrete Keyed
  leanSphincs.Quantum.Fibers

variable [Params] {n : ℕ}

/-- **A first request at user `u`**: one more page in `u`'s journal only. -/
def pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) : Fin n → Journal :=
  Function.update j u ((j u).push r)

theorem pushAt_self (j : Fin n → Journal) (u : Fin n) (r : Page) :
    pushAt j u r u = (j u).push r :=
  Function.update_self ..

theorem pushAt_ne (j : Fin n → Journal) {u v : Fin n} (h : v ≠ u) (r : Page) :
    pushAt j u r v = j v :=
  Function.update_of_ne h ..

/-- The pages of a pushed journal vector: the new page at `u`, all old pages. -/
theorem mem_pushAt_pages {j : Fin n → Journal} {u v : Fin n} {r x : Page} :
    x ∈ (pushAt j u r v).pages ↔ (v = u ∧ x = r) ∨ x ∈ (j v).pages := by
  by_cases h : v = u
  · subst h
    rw [pushAt_self]
    simp [Journal.push]
  · rw [pushAt_ne j h]
    simp [h]

theorem pages_pushAt_mono {j : Fin n → Journal} {u v : Fin n} {r x : Page}
    (hx : x ∈ (j v).pages) : x ∈ (pushAt j u r v).pages :=
  mem_pushAt_pages.mpr (.inr hx)

theorem batches_pushAt_mono {j : Fin n → Journal} {u v : Fin n} {r : Page} {g : Batch}
    (hg : g ∈ (j v).batches) : g ∈ (pushAt j u r v).batches := by
  by_cases h : v = u
  · subst h
    rw [pushAt_self, Journal.batches_push]
    exact List.mem_cons_of_mem _ hg
  · rwa [pushAt_ne j h]

/-- The disclosures of every user. -/
def seenₙ (j : Fin n → Journal) : Fin n → Multiset ForsPrice.View := fun u ↦ (j u).seen

theorem seenₙ_pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) :
    seenₙ (pushAt j u r) = Function.update (seenₙ j) u (seenₙ j u + r.feed) := by
  funext v
  by_cases h : v = u
  · subst h
    rw [Function.update_self, seenₙ, pushAt_self, Journal.seen_push]
    rfl
  · rw [Function.update_of_ne h, seenₙ, seenₙ, pushAt_ne j h]

/-- **The pooled disclosures** grow by the page's feed. -/
theorem sum_seenₙ_pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) :
    ∑ v, seenₙ (pushAt j u r) v = (∑ v, seenₙ j v) + r.feed := by
  rw [seenₙ_pushAt, Finset.sum_update_of_mem (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (seenₙ j) (Finset.mem_univ u), Finset.sdiff_singleton_eq_erase,
    add_right_comm]

theorem seenₙ_le_pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) :
    seenₙ j ≤ seenₙ (pushAt j u r) := by
  intro v
  rw [seenₙ_pushAt]
  by_cases h : v = u
  · subst h
    rw [Function.update_self]
    exact Multiset.le_add_right _ _
  · rw [Function.update_of_ne h]

/-- The slice of the tagged memo at user `u`. -/
def memoAt (t : Memo (Key n)) (u : Fin n) : Cut.Memo := fun m ↦ t (u, m)

theorem memoAt_update_self (t : Memo (Key n)) (u : Fin n) (m : Req) (o : Option Private.Word) :
    memoAt (Function.update t (u, m) o) u = Function.update (memoAt t u) m o := by
  funext m'
  by_cases h : m' = m
  · subst h
    simp [memoAt]
  · simp [memoAt, Function.update_of_ne h,
      Function.update_of_ne (fun e : (u, m') = (u, m) ↦ h (Prod.ext_iff.mp e).2)]

theorem memoAt_update_ne (t : Memo (Key n)) {u v : Fin n} (h : v ≠ u) (m : Req)
    (o : Option Private.Word) : memoAt (Function.update t (u, m) o) v = memoAt t v := by
  funext m'
  simp [memoAt, Function.update_of_ne (fun e : (v, m') = (u, m) ↦ h (Prod.ext_iff.mp e).1)]

theorem localLog_append_self (u : Fin n) (l : Log n) (x : Req × Resp) :
    localLog u (l ++ [(u, x)]) = localLog u l ++ [x] := by
  simp [localLog, List.filterMap_append]

theorem localLog_append_ne {u v : Fin n} (h : v ≠ u) (l : Log n) (x : Req × Resp) :
    localLog v (l ++ [(u, x)]) = localLog v l := by
  simp [localLog, List.filterMap_append, Ne.symm h]

/-- **Every user's journal fits its projected log and its slice of the memo.** -/
def Fitsₙ (valid : Fin n → Page → Prop) (reply : Fin n → Page → Resp) (j : Fin n → Journal)
    (l : Log n) (t : Memo (Key n)) : Prop :=
  ∀ u, Journal.Fits (valid u) (reply u) (j u) (localLog u l) (memoAt t u)

variable {valid : Fin n → Page → Prop} {reply : Fin n → Page → Resp} {j : Fin n → Journal}
  {l : Log n} {t : Memo (Key n)}

theorem fitsₙ_start : Fitsₙ valid reply (fun _ ↦ Journal.start) [] (fun _ ↦ none) :=
  fun _ ↦ Journal.fits_start

/-- **A first request** of `(u, r.msg)`: one page at `u`, the response in the log, the word in
the memo. -/
theorem Fitsₙ.push (h : Fitsₙ valid reply j l t) (u : Fin n) (r : Page) (hr : valid u r)
    (hm : t (u, r.msg) = none) :
    Fitsₙ valid reply (pushAt j u r) (l ++ [(u, r.msg, reply u r)])
      (Function.update t (u, r.msg) (some r.word)) := by
  intro v
  by_cases hv : v = u
  · subst hv
    rw [pushAt_self, localLog_append_self, memoAt_update_self]
    exact (h v).push r hr hm
  · rw [pushAt_ne j hv, localLog_append_ne hv, memoAt_update_ne t hv]
    exact h v

/-- **A repeat** of `(u, r.msg)`: the real response again in the log, nothing else. -/
theorem Fitsₙ.reuse (h : Fitsₙ valid reply j l t) {u : Fin n} {r : Page}
    (hr : r ∈ (j u).pages) : Fitsₙ valid reply j (l ++ [(u, r.msg, reply u r)]) t := by
  intro v
  by_cases hv : v = u
  · subst hv
    rw [localLog_append_self]
    exact (h v).reuse hr
  · rw [localLog_append_ne hv]
    exact h v

theorem Fitsₙ.word (h : Fitsₙ valid reply j l t) {u : Fin n} {r : Page}
    (hr : r ∈ (j u).pages) : t (u, r.msg) = some r.word :=
  (h u).word r hr

/-- **A memo hit is a page**: the recorded word of `(u, m)` is that of a page of `u`. -/
theorem Fitsₙ.used (h : Fitsₙ valid reply j l t) {u : Fin n} {m : Req} {w : Private.Word}
    (hw : t (u, m) = some w) : ∃ r ∈ (j u).pages, r.msg = m ∧ r.word = w :=
  (h u).used m w hw

/-- **A memo miss has no page**. -/
theorem Fitsₙ.fresh (h : Fitsₙ valid reply j l t) {u : Fin n} {m : Req}
    (hm : t (u, m) = none) : ∀ r ∈ (j u).pages, r.msg ≠ m := by
  intro r hr he
  have hw := h.word hr
  rw [he, hm] at hw
  cases hw

theorem Fitsₙ.pages (h : Fitsₙ valid reply j l t) {u : Fin n} {r : Page}
    (hr : r ∈ (j u).pages) : valid u r :=
  (h u).pages r hr

/-- Every tagged log entry is the reply of a page of its user. -/
theorem Fitsₙ.log (h : Fitsₙ valid reply j l t) {u : Fin n} {x : Req × Resp}
    (hx : (u, x) ∈ l) : ∃ r ∈ (j u).pages, x = (r.msg, reply u r) :=
  (h u).log x ((mem_localLog u l x).mpr hx)

end leanSphincs.QuantumGame.Multi.Shared

end
