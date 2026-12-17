module

public import Proof.Qrpm.Assembly.Book
public import Proof.Qrom.Multi.Journal

@[expose] public section

/-!
# The QRPM journals of all users, one tagged log, one tagged memo

User `i` keeps the scalar QRPM journal of its own material `material p (A i) (T i)` and rounds
`y i`, against the shared permutation `π` and the shared static triple `t`. Validity and replies
are the scalar `Book.valid`, `Book.reply` of that user (`validJ`, `replyJ`), and the journals fit the
chronological tagged log and the tagged memo slice by slice (`FitsJ`, the instance of
`Shared.Fitsₙ`): the output user's slice is the scalar `Journal.Fits` against `localLog`.

* `batchesJ`: the installed batches of every user; `batchesJ_start` (only the setup batch),
  `batchesJ_pushAt` (a first request at `u` pushes its batch at `u` only).
* `visitedJ`: a typed pair visited by a page of the user; `visitedJ_pushAt` (old pairs stay
  visited, the new page's pairs are added at `u` only), `visitedJ_pushAt_ne`.
* `seen_pushAt_self`, `seen_pushAt_ne`: a new page discloses at its owner only.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security Keyed Shared _root_.Quantum

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (t : SpongeKeys X Z)

/-- Validity of a page of user `i`: the scalar validity at `i`'s material. -/
def validJ (i : Fin n) (r : @Page p.params) : Prop :=
  Book.valid π p (A i) (T i) (y i) t r

/-- The reply of a page of user `i`: the scalar reply at `i`'s material. -/
noncomputable def replyJ (i : Fin n) (r : @Page p.params) : Resp :=
  Book.reply p (A i) (T i) (y i) r

/-- **The journals fit the tagged log and memo**, slice by slice. -/
abbrev FitsJ (j : Fin n → @Journal p.params) (l : Multi.Log n) (mo : Memo (Key n)) : Prop :=
  letI := p.params
  Fitsₙ (validJ π p A T y t) (replyJ p A T y) j l mo

variable {π p A T y t}

theorem fitsJ_start :
    FitsJ π p A T y t (fun _ ↦ @Journal.start p.params) [] (fun _ ↦ none) := by
  let _ := p.params
  exact fitsₙ_start

/-- **The output user's slice** is the scalar fit against its projected log and memo slice. -/
theorem FitsJ.local {j : Fin n → @Journal p.params} {l : Multi.Log n} {mo : Memo (Key n)}
    (h : FitsJ π p A T y t j l mo) (u : Fin n) :
    letI := p.params
    Journal.Fits (Book.valid π p (A u) (T u) (y u) t) (Book.reply p (A u) (T u) (y u)) (j u)
      (localLog u l) (memoAt mo u) :=
  h u

section generic

variable [Params]

/-- The installed batches of every user. -/
def batchesJ (j : Fin n → Journal) (i : Fin n) : List Batch :=
  (j i).batches

/-- **A visited pair of user `i`**: some page of `i` scans the typed pair `(m, ρ)`. -/
def visitedJ (j : Fin n → Journal) (i : Fin n) (m : Message) (ρ : Randomness) : Prop :=
  ∃ r ∈ (j i).pages, ∃ c ∈ r.scan, decMessage r.msg = m ∧ toRand c.1 = ρ

theorem batchesJ_start : batchesJ (fun _ ↦ Journal.start) = fun (_ : Fin n) ↦ [none] :=
  rfl

theorem none_mem_batchesJ (j : Fin n → Journal) (i : Fin n) : none ∈ batchesJ j i :=
  Journal.batch_root (j i)

/-- **A first request at `u` pushes its batch at `u` only.** -/
theorem batchesJ_pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) :
    batchesJ (pushAt j u r) =
      Function.update (batchesJ j) u (r.batch :: batchesJ j u) := by
  funext v
  by_cases h : v = u
  · subst h
    rw [Function.update_self, batchesJ, pushAt_self, Journal.batches_push]
    rfl
  · rw [Function.update_of_ne h, batchesJ, batchesJ, pushAt_ne j h]

/-- **Old visited pairs stay visited**, at every user. -/
theorem visitedJ_pushAt {j : Fin n → Journal} {i : Fin n} {m : Message}
    {ρ : Randomness} (h : visitedJ j i m ρ) (u : Fin n) (r : Page) :
    visitedJ (pushAt j u r) i m ρ := by
  obtain ⟨r', hr', c, hc, he⟩ := h
  exact ⟨r', pages_pushAt_mono hr', c, hc, he⟩

/-- **The visited pairs after a first request**: the new page's pairs at `u`, the old ones. -/
theorem visitedJ_pushAt_iff {j : Fin n → Journal} {u i : Fin n} {r : Page}
    {m : Message} {ρ : Randomness} :
    visitedJ (pushAt j u r) i m ρ ↔
      (i = u ∧ ∃ c ∈ r.scan, decMessage r.msg = m ∧ toRand c.1 = ρ) ∨ visitedJ j i m ρ := by
  constructor
  · rintro ⟨r', hr', c, hc, he⟩
    rcases mem_pushAt_pages.mp hr' with ⟨rfl, rfl⟩ | hr'
    · exact .inl ⟨rfl, c, hc, he⟩
    · exact .inr ⟨r', hr', c, hc, he⟩
  · rintro (⟨rfl, c, hc, he⟩ | h)
    · exact ⟨r, mem_pushAt_pages.mpr (.inl ⟨rfl, rfl⟩), c, hc, he⟩
    · exact visitedJ_pushAt h u r

/-- **A first request at `u` visits nothing new at another user.** -/
theorem visitedJ_pushAt_ne {j : Fin n → Journal} {u i : Fin n} (hi : i ≠ u)
    (r : Page) (m : Message) (ρ : Randomness) :
    visitedJ (pushAt j u r) i m ρ ↔ visitedJ j i m ρ := by
  rw [visitedJ, visitedJ, pushAt_ne j hi]

theorem seen_pushAt_self (j : Fin n → Journal) (u : Fin n) (r : Page) :
    (pushAt j u r u).seen = (j u).seen + r.feed := by
  rw [pushAt_self, Journal.seen_push]

theorem seen_pushAt_ne (j : Fin n → Journal) {u v : Fin n} (h : v ≠ u)
    (r : Page) : (pushAt j u r v).seen = (j v).seen := by
  rw [pushAt_ne j h]

end generic

/-- The visited pairs are the scalar ones of the user's journal. -/
theorem visitedJ_iff (j : Fin n → @Journal p.params) (i : Fin n) (m : Message)
    (ρ : @Randomness p.params) : @visitedJ n p.params j i m ρ ↔ Book.visited p (j i) m ρ :=
  Iff.rfl

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
