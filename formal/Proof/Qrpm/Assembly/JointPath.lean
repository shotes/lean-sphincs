module

public import Proof.Qrpm.Assembly.PublishPath
public import Proof.Quantum.StaticWave.SecretPlan

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Paths.Joint

open QuantumBridge Security Security.Graph Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped Classical

variable [Params]

/-- The structural rows beside the private words of the secret table. -/
abbrev Coord := Slot ⊕ Qrom.Assembly.Chunks.Loc

abbrev Circuit (M : Type) := tmplSpec X Z Coord (GraphSigner.Field Val) M (fun _ ↦ True)

variable {M : Type} {A B : QReg} {α : Type}

/-- Read one structural coordinate and record its label. -/
noncomputable def peek (i : Slot) (k : Val i → QComp (Circuit M) A B α) : QComp (Circuit M) A B α :=
  revealThen _ {.inl i} fun r ↦ k (r.1 ⟨.inl i, Finset.mem_singleton_self _⟩)

theorem peek_erases {y : Round → X} {f : JointKey} {T : Private.Table} {L : Hw X Z} (i : Slot)
    {k : Val i → QComp (Circuit M) A B α} {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases L (GraphSigner.assign (V := Val) (assignment y f) T) (k (assignment y f i)) z) :
    Erases L (GraphSigner.assign (V := Val) (assignment y f) T) (peek i k) z := by
  unfold peek
  exact Erases.reveal ({.inl i} : Finset Coord)
    (fun u ↦ k (u ⟨.inl i, Finset.mem_singleton_self _⟩)) hk

theorem peek_disc (i : Slot) {k : Val i → QComp (Circuit M) A B α} {N : Finset Coord}
    (h : ∀ v, Disc (k v) N) : Disc (peek i k) N :=
  disc_revealThen _ _ _ fun _ ↦ disc_mono _ Finset.subset_union_left (h _)

variable (π : Equiv.Perm (X × Z))

/-- `Paths.openRound` on the joint coordinates: the same three reveals and three programs. -/
noncomputable def openRound (r : Round) (s : X × Z) (k : X × Z → QComp (Circuit M) A B α) :
    QComp (Circuit M) A B α :=
  peek (.inr (.inl s.1)) fun a ↦
    let u := π (s.1, s.2 + (show Z from a))
    peek (.inr (.inr u.1)) fun b ↦
      let c := u.2 + (show Z from b)
      peek (.inl r) fun w ↦
        progThen (.programK ∅ fun _ ↦ (s.1, a)) trivial <|
        progThen (.programK' ∅ fun _ ↦ (u.1, b)) trivial <|
        progThen (.programH ∅ fun _ ↦ (c, (show X from w) - u.1)) trivial <|
          k (w, c)

theorem openRound_disc (r : Round) (s : X × Z) {k : X × Z → QComp (Circuit M) A B α}
    {N : Finset Coord} (h : ∀ w, Disc (k w) N) : Disc (openRound π r s k) N := by
  refine peek_disc _ fun a ↦ peek_disc _ fun b ↦ peek_disc _ fun w ↦ ?_
  exact disc_progThen _ _ _ _ (Finset.empty_subset _) <|
    disc_progThen _ _ _ _ (Finset.empty_subset _) <|
    disc_progThen _ _ _ _ (Finset.empty_subset _) (h _)

theorem openRound_keeps (r : Round) (s : X × Z) {k : X × Z → QComp (Circuit M) A B α}
    (h : ∀ w, KeepsLab (k w)) : KeepsLab (openRound π r s k) := by
  unfold openRound peek
  refine keepsLab_revealThen _ _ fun _ ↦ keepsLab_revealThen _ _ fun _ ↦
    keepsLab_revealThen _ _ fun _ ↦ ?_
  exact keepsLab_progThen _ _ _ (keepsLab_progThen _ _ _ (keepsLab_progThen _ _ _ (h _)))

variable (mat : Mat) (y : Round → X) (f : JointKey) (T : Private.Table)

theorem openRound_erases (hi : Function.Injective (capAt mat π y f)) (r : Round)
    {k : X × Z → QComp (Circuit M) A B α} {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y r, capAt mat π y f r)) z) :
    Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k) z := by
  refine peek_erases _ (peek_erases _ (peek_erases _ ?_))
  refine Erases.program (Erases.program (Erases.program hk _ trivial ?_) _ trivial ?_) _ trivial ?_
  · exact program_h π mat y f hi r
  · exact program_k' π mat y f r
  · have h := program_k π mat y f r
    unfold xp at h
    rw [← entr_fst mat π (keys f).1 (keys f).2] at h
    exact h

variable (s : Position) (bs : List X)

/-- `Paths.openThrough` on the joint coordinates. Each round is entered from the previous
round's state; the endpoint is the actual rate. -/
noncomputable def openThrough : (j : ℕ) → j < nBlk s →
    (X × Z → QComp (Circuit M) A B α) → QComp (Circuit M) A B α
  | 0, h, k => openRound π (atBlock s 0 h) (bs.getD 0 0, 0) k
  | j+1, h, k => openThrough j (by omega) fun t ↦
      openRound π (atBlock s (j+1) h) (t.1 + bs.getD (j+1) 0, t.2) k

theorem openThrough_disc (j : ℕ) (hj : j < nBlk s) {N : Finset Coord}
    (k : X × Z → QComp (Circuit M) A B α) (hk : ∀ x, Disc (k x) N) :
    Disc (openThrough π s bs j hj k) N := by
  induction j generalizing k with
  | zero => exact openRound_disc _ _ _ hk
  | succ j ih =>
    rw [openThrough]
    exact ih _ _ fun _ ↦ openRound_disc _ _ _ hk

theorem openThrough_keeps (j : ℕ) (hj : j < nBlk s)
    (k : X × Z → QComp (Circuit M) A B α) (hk : ∀ x, KeepsLab (k x)) :
    KeepsLab (openThrough π s bs j hj k) := by
  induction j generalizing k with
  | zero => exact openRound_keeps _ _ _ hk
  | succ j ih =>
    rw [openThrough]
    exact ih _ _ fun _ ↦ openRound_keeps _ _ _ hk

variable (hi : Function.Injective (capAt mat π y f))
include hi

theorem openThrough_erases (j : ℕ) (hj : j < nBlk s) (k : X × Z → QComp (Circuit M) A B α)
    {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj))) z) :
    Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (openThrough π s (bl mat y s) j hj k) z := by
  induction j generalizing k with
  | zero => exact openRound_erases π mat y f T hi (atBlock s 0 hj) hk
  | succ j ih =>
    rw [openThrough]
    refine ih _ _ ?_
    have he : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [he]
    exact openRound_erases π mat y f T hi (atBlock s (j+1) hj) hk

/-- Exact erasure on every canonical path with the private words beside the structural rows. -/
theorem openPath_erases (k : X → QComp (Circuit M) A B α)
    {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y (lastR s))) z) :
    Erases (frozen mat π y f) (GraphSigner.assign (V := Val) (assignment y f) T)
      (openThrough π s (bl mat y s) (nBlk s - 1) (by have := nBlk_pos s; omega) fun t ↦ k t.1) z :=
  openThrough_erases π mat y f T s hi _ _ _ hk

end leanSphincs.QuantumGame.Qrpm.Paths.Joint
