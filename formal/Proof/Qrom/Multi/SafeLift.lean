module

public import Proof.Quantum.Multi.Lens
public import Proof.Quantum.StaticWave.Support

@[expose] public section

/-!
# Lifting a support invariant through one user's stage

The classical book of the global runtime is the hardwired register and the disclosed set of
tagged coordinates `Finset (Fin n × S)`. User `u` sees the hardwired register and the preimage of
the disclosed set under `(u, ·)` (`bookAt u`). Conversely a local book `l` reached by a stage of
`u` from the global book `g` is glued back as `(l.1, g.2 ∪ l.2.map (tagEmb u))` (`glue g u l`).

* `advance_glue`: one lifted port advances the glued book as the local port advances the local
  book: no foreign coordinate is ever disclosed by user `u`.
* `Safe.liftR`: a local stage safe for the glued predicates is a global stage safe for the
  predicates, from the glued book (`glue_bookAt`: the global book is the glue of its view).
* `Safe.frame`: a predicate preserved by every advance is carried through a safe stage.
* `Safe.liftR_frame`: the lift, with a frame of foreign predicates preserved by hardwiring.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly StaticWave.Support

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S : Type} [DecidableEq S] {M : Type}

/-- **User `u`'s book** of a global book: the hardwired register and the disclosed coordinates
of `u`. -/
noncomputable def bookAt (u : Fin n) (g : Book X Z (Fin n × S)) : Book X Z S :=
  (g.1, g.2.preimage (Prod.mk u) fun _ _ _ _ h ↦ Prod.mk_right_injective u h)

theorem mem_bookAt {u : Fin n} {g : Book X Z (Fin n × S)} {s : S} :
    s ∈ (bookAt u g).2 ↔ (u, s) ∈ g.2 := by
  unfold bookAt
  exact Finset.mem_preimage (hf := fun _ _ _ _ h ↦ Prod.mk_right_injective u h)

/-- **A local book of user `u` glued into the global book `g`.** -/
def glue (g : Book X Z (Fin n × S)) (u : Fin n) (l : Book X Z S) : Book X Z (Fin n × S) :=
  (l.1, g.2 ∪ l.2.map (tagEmb u))

theorem mem_glue {g : Book X Z (Fin n × S)} {u : Fin n} {l : Book X Z S} {c : Fin n × S} :
    c ∈ (glue g u l).2 ↔ c ∈ g.2 ∨ (c.1 = u ∧ c.2 ∈ l.2) := by
  obtain ⟨u', s⟩ := c
  simp only [glue, Finset.mem_union, Finset.mem_map, tagEmb, Function.Embedding.coeFn_mk,
    Prod.mk.injEq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, h⟩
    exact ⟨s, h, rfl, rfl⟩

theorem glue_bookAt (g : Book X Z (Fin n × S)) (u : Fin n) : glue g u (bookAt u g) = g := by
  refine Prod.ext rfl (Finset.ext fun c ↦ ?_)
  rw [mem_glue]
  refine ⟨fun h ↦ h.elim id fun ⟨hu, hs⟩ ↦ ?_, Or.inl⟩
  obtain ⟨u', s⟩ := c
  cases hu
  exact mem_bookAt.mp hs

/-- The view of user `u` of a glued book is the local book, once it contains the view of `g`. -/
theorem bookAt_glue {g : Book X Z (Fin n × S)} {u : Fin n} {l : Book X Z S}
    (h : (bookAt u g).2 ⊆ l.2) : bookAt u (glue g u l) = l := by
  refine Prod.ext rfl (Finset.ext fun s ↦ ?_)
  rw [mem_bookAt, mem_glue]
  exact ⟨fun h' ↦ h'.elim (fun hg ↦ h (mem_bookAt.mpr hg)) And.right, fun hs ↦ .inr ⟨rfl, hs⟩⟩

/-- The view of a foreign user of a glued book is that of `g`, with the hardwiring of `l`. -/
theorem bookAt_glue_ne {g : Book X Z (Fin n × S)} {u v : Fin n} (hv : v ≠ u)
    (l : Book X Z S) : bookAt v (glue g u l) = (l.1, (bookAt v g).2) := by
  refine Prod.ext rfl (Finset.ext fun s ↦ ?_)
  rw [mem_bookAt, mem_glue, mem_bookAt]
  exact ⟨fun h ↦ h.elim id fun h' ↦ (hv h'.1).elim, Or.inl⟩

/-- **A lifted port advances the glued book** as the local port advances the local book. -/
theorem advance_glue (g : Book X Z (Fin n × S)) (u : Fin n) (l : Book X Z S)
    (i : (recHwSpec X Z S M).Port) :
    advance (glue g u l) (recPort u i) = glue g u (advance l i) := by
  rcases i with ((i | c) | c) | T
  · rfl
  · cases c <;> rfl
  · rfl
  · refine Prod.ext rfl ?_
    change (g.2 ∪ l.2.map (tagEmb u)) ∪ T.map (tagEmb u) = g.2 ∪ (l.2 ∪ T).map (tagEmb u)
    rw [Finset.map_union, Finset.union_assoc]

variable {A : QReg} {Ω : QReg → Type}

/-- **The support invariant lifts through user `u`'s stage.** -/
theorem Safe.liftR (u : Fin n) {I Q : Book X Z (Fin n × S) → Prop} (g : Book X Z (Fin n × S))
    {x : Tree X Z S M Ω A} {l : Book X Z S}
    (h : Safe (fun l ↦ I (glue g u l)) (fun l ↦ Q (glue g u l)) x l) :
    Safe I Q (Multi.liftR u x) (glue g u l) := by
  induction x using IFreeM.inductionOn generalizing l with
  | pure _ _ => exact h
  | liftBind _ c k ih =>
    rcases c with o | ⟨i, E, ℓ⟩
    · exact fun b ↦ ih _ (h b)
    · refine ⟨?_, fun b ↦ ?_⟩
      · have hp := h.1
        rcases i with ((i | c) | c) | T
        · exact hp
        · cases c <;> exact ⟨hp.1, readKeeps_tagRead u hp.2⟩
        · trivial
        · trivial
      · have hb := ih _ (h.2 ((recLens (L := LocalSig.instruments.{0}) u).toFunB _
          (.query i E ℓ) b))
        rw [← advance_glue g u l i] at hb
        rcases i with ((i | c) | c) | T
        · exact hb
        · cases c <;> exact hb
        · exact hb
        · exact hb

variable {I Q I' Q' P : Book X Z S → Prop} {d : Book X Z S}

/-- **A predicate preserved by every advance is carried through a safe stage.** -/
theorem Safe.frame (hP : ∀ e i, P e → P (advance (M := M) e i)) (hd : P d)
    (hI : ∀ e, I e → P e → I' e) (hQ : ∀ e, Q e → P e → Q' e) {x : Tree X Z S M Ω A}
    (h : Safe I Q x d) : Safe I' Q' x d := by
  induction x using IFreeM.inductionOn generalizing d with
  | pure _ _ => exact hQ _ h hd
  | liftBind _ c k ih =>
    rcases c with o | ⟨i, E, ℓ⟩
    · exact fun b ↦ ih b hd (h b)
    · refine ⟨?_, fun b ↦ ih b (hP d i hd) (h.2 b)⟩
      have hp := h.1
      rcases i with ((i | c) | c) | T
      · exact hI d hp hd
      · exact ⟨hI d hp.1 hd, hp.2⟩
      · trivial
      · trivial

/-- **Lift with a foreign frame.** A predicate `F v` of each foreign user `v`, preserved by
hardwiring cells, holds throughout user `u`'s stage. The global invariant and postcondition
follow from the local ones of `u` and the foreign frame. -/
theorem Safe.liftR_frame (u : Fin n) {F : Fin n → Book X Z S → Prop}
    (hF : ∀ v l (c : HwProg X Z), F v l → F v (progUpdate c l.1, l.2))
    {g : Book X Z (Fin n × S)} (hg : ∀ v ≠ u, F v (bookAt v g))
    {I' Q' : Book X Z (Fin n × S) → Prop}
    (hI : ∀ g', I (bookAt u g') → (∀ v ≠ u, F v (bookAt v g')) → I' g')
    (hQ : ∀ g', Q (bookAt u g') → (∀ v ≠ u, F v (bookAt v g')) → Q' g')
    {x : Tree X Z S M Ω A} (h : Safe I Q x (bookAt u g)) : Safe I' Q' (Multi.liftR u x) g := by
  rw [← glue_bookAt g u]
  refine Safe.liftR u g (Safe.frame (P := fun l ↦ (bookAt u g).2 ⊆ l.2 ∧
    ∀ v ≠ u, F v (bookAt v (glue g u l))) ?_ ⟨subset_rfl, fun v hv ↦ ?_⟩
    (fun e he hP ↦ hI _ (by rwa [bookAt_glue hP.1]) hP.2)
    (fun e he hP ↦ hQ _ (by rwa [bookAt_glue hP.1]) hP.2) h)
  · rintro e (((i | c) | c) | T) ⟨hs, hf⟩
    · exact ⟨hs, hf⟩
    · exact ⟨hs, hf⟩
    · refine ⟨hs, fun v hv ↦ ?_⟩
      have := hF v _ c (hf v hv)
      rw [bookAt_glue_ne hv] at this ⊢
      exact this
    · refine ⟨hs.trans Finset.subset_union_left, fun v hv ↦ ?_⟩
      have := hf v hv
      rw [bookAt_glue_ne hv] at this ⊢
      exact this
  · rw [glue_bookAt]
    exact hg v hv

end leanSphincs.QuantumGame.Multi.Shared

end
