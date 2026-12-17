module

public import Proof.Qrpm.Multi.Record
public import Proof.Qrpm.Multi.Lens

@[expose] public section

/-!
# Recording support along a user's lane

A local realized program of one user, lifted into the global runtime along a `Lane` (`liftR`),
keeps the support invariants of the local program on the user's view of the shared ledger
(`Lane.book`: the shared hardware and the preimage of the record set).

* `Lane.Ext d₀ d`: from `d₀`, the hardware only grew and the record only gained coordinates of
  the lane. Every lifted port keeps it (`Lane.ext_advance`).
* `Lane.book_advance`: the view of the advanced global ledger is the advanced local view: program
  ports act on the shared hardware alike, a record of `T` records `T.map emb`.
* **`Lane.safe_liftR`**: `Safe I Q y (ι.book d)` gives `Safe I' Q' (ι.liftR y) d` for any global
  `I'`, `Q'` implied by the local ones on the books reachable from `d₀`.
* **`Lane.safe_liftR_guarded`**: for a lane of user `j` along `tagAt j`, a program guarded for
  `j` is globally guarded (`Guardedₙ`) from a globally guarded start: every other user's
  projection only sees hardware growth and no new private record.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.StaticWave.Support
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

namespace Lane

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type} {E : G → Type} {M : Type}
  (ι : Lane n D E)

/-- **The user's view of the shared ledger**: the shared hardware, the preimage of the record. -/
noncomputable def book (d : Book X Z G) : Book X Z S :=
  (d.1, d.2.preimage ι.emb fun _ _ _ _ h ↦ ι.emb.injective h)

theorem mem_book {d : Book X Z G} {s : S} : s ∈ (ι.book d).2 ↔ ι.emb s ∈ d.2 :=
  Finset.mem_preimage (hf := fun _ _ _ _ h ↦ ι.emb.injective h)

/-- From `d₀`, the hardware only grew and the record only gained coordinates of the lane. -/
def Ext (d₀ d : Book X Z G) : Prop := HwKept d₀.1 d.1 ∧ ∀ g ∈ d.2, g ∈ d₀.2 ∨ ∃ s, ι.emb s = g

theorem ext_refl (d : Book X Z G) : ι.Ext d d :=
  ⟨⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩, fun _ h ↦ .inl h⟩

/-- **The view of an advanced ledger is the advanced view.** -/
theorem book_advance (d : Book X Z G) (i : (recHwSpec X Z S M).Port) :
    ι.book (advance (M := Fin n → M) d (ι.recPort i)) = advance (M := M) (ι.book d) i := by
  rcases i with ((i | c) | c) | T
  · rfl
  · cases c <;> rfl
  · rfl
  · refine Prod.ext rfl (Finset.ext fun s ↦ ?_)
    change s ∈ (ι.book (d.1, d.2 ∪ T.map ι.emb)).2 ↔ s ∈ (ι.book d).2 ∪ T
    simp only [mem_book, Finset.mem_union, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right]

/-- **Every lifted port stays reachable.** -/
theorem ext_advance {d₀ d : Book X Z G} (h : ι.Ext d₀ d) (i : (recHwSpec X Z S M).Port) :
    ι.Ext d₀ (advance (M := Fin n → M) d (ι.recPort i)) := by
  rcases i with ((i | c) | c) | T
  · exact h
  · cases c <;> exact h
  · exact ⟨h.1.trans (hwKept_progUpdate c d.1), h.2⟩
  · refine ⟨h.1, fun g hg ↦ ?_⟩
    rcases Finset.mem_union.mp hg with hg | hg
    · exact h.2 g hg
    · obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hg
      exact .inr ⟨s, rfl⟩

/-- **Recording support along a lane**: the local support invariants of a realized program on
the user's view give the global ones on every reachable ledger. -/
theorem safe_liftR {I Q : Book X Z S → Prop} {I' Q' : Book X Z G → Prop} {d₀ : Book X Z G}
    (hI : ∀ e, ι.Ext d₀ e → I (ι.book e) → I' e) (hQ : ∀ e, ι.Ext d₀ e → Q (ι.book e) → Q' e)
    {Ω : QReg → Type} {A : QReg} (y : Tree X Z S M Ω A) {d : Book X Z G} (hd : ι.Ext d₀ d)
    (h : Safe I Q y (ι.book d)) : Safe I' Q' (ι.liftR y) d := by
  induction y using IPFunctor.IFreeM.inductionOn generalizing d with
  | pure _ _ => exact hQ d hd h
  | liftBind A c k ih =>
    rcases c with o | ⟨((i | c) | c) | T, F, ℓ⟩
    · exact fun b ↦ ih _ hd (h b)
    · exact ⟨hI d hd h.1, fun b ↦ ih _ (ι.ext_advance hd (.inl (.inl (.inl i)))) (h.2 _)⟩
    · cases c <;>
        exact ⟨⟨hI d hd h.1.1, ι.readKeeps_read h.1.2⟩,
          fun b ↦ ih _ (ι.ext_advance hd (.inl (.inl (.inr _)))) (h.2 _)⟩
    · exact ⟨trivial, fun b ↦ ih _ (ι.ext_advance hd (.inl (.inr c))) (h.2 _)⟩
    · refine ⟨trivial, fun b ↦ ih _ (ι.ext_advance hd (.inr T)) ?_⟩
      rw [ι.book_advance d (.inr T)]
      exact h.2 _

end generic

section guarded

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumBridge
open scoped Classical

variable [Params] {n : ℕ} (ι : Lane n (GraphSigner.Field Paths.Val) Field)

/-- A lane of its user along `tagAt` views the shared ledger as `projBook`. -/
theorem book_eq (hι : ∀ s, ι.emb s = tagAt ι.user s) (d : Book X Z (Coord n)) :
    ι.book d = projBook ι.user d :=
  Prod.ext rfl (Finset.ext fun s ↦ by rw [mem_book, mem_projBook, hι])

variable {π : Equiv.Perm (X × Z)} {mat : Fin n → Paths.Mat} {y : Fin n → Paths.Round → X}
  {f : JointKey} {hsb : shakeBytes = 20480}

/-- Other users keep their private records along a lane of `tagAt`. -/
theorem privKept_ext (hι : ∀ s, ι.emb s = tagAt ι.user s) {d₀ e : Book X Z (Coord n)}
    (he : ι.Ext d₀ e) {i : Fin n} (hi : ι.user ≠ i) :
    PrivKept (projBook i d₀) (projBook i e) := by
  intro s hs hm
  rcases he.2 _ (mem_projBook.mp hm) with h | ⟨t, ht⟩
  · exact mem_projBook.mpr h
  · rw [hι] at ht
    exact absurd ht (tagAt_ne hi.symm hs ∘ Eq.symm)

/-- **Global guarding along a lane**: from a globally guarded start, the lifted program of a
program guarded for its user is globally guarded, and its local postcondition holds on the
user's projection, with every other user still guarded. -/
theorem safe_liftR_guarded (hι : ∀ s, ι.emb s = tagAt ι.user s) {M : Type}
    {Q : Ledger → Prop} {Ω : QReg → Type} {A : QReg}
    (yt : Tree X Z Paths.Joint.Coord M Ω A) {d₀ : Book X Z (Coord n)}
    (h₀ : Guardedₙ π mat y f hsb d₀)
    (h : Safe (guarded π (mat ι.user) (y ι.user) f hsb) Q yt (projBook ι.user d₀)) :
    Safe (Guardedₙ π mat y f hsb)
      (fun e ↦ Q (projBook ι.user e) ∧
        ∀ i, ι.user ≠ i → guarded π (mat i) (y i) f hsb (projBook i e))
      (ι.liftR yt) d₀ := by
  have hoth : ∀ e, ι.Ext d₀ e → ∀ i, ι.user ≠ i → guarded π (mat i) (y i) f hsb (projBook i e) :=
    fun e he i hi ↦ guarded_transport π (mat i) (y i) f hsb (h₀ i) he.1 (ι.privKept_ext hι he hi)
  refine ι.safe_liftR (fun e he hg i ↦ ?_) (fun e he hq ↦ ⟨?_, hoth e he⟩) yt (ι.ext_refl d₀)
    (by rwa [ι.book_eq hι])
  · by_cases hi : ι.user = i
    · subst hi
      rwa [ι.book_eq hι] at hg
    · exact hoth e he i hi
  · rwa [ι.book_eq hι] at hq

end guarded

end Lane

end leanSphincs.QuantumGame.Multi.Qrpm
