module

public import Proof.Qrpm.Assembly.Publish

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Paths

open QuantumBridge Security Security.Graph Stopped _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable [Params] {M : Type} {A B : QReg} {α : Type}

def atBlock (s : Position) (j : ℕ) (h : j < nBlk s) : Round :=
  ⟨(s, ⟨j, h.trans_le (nBlk_le s)⟩), h⟩

variable (π : Equiv.Perm (X × Z)) (s : Position) (bs : List X)

/-- The caller has disclosed the payload. Each subsequent round is entered from the
previous round's state, not sampled separately. The endpoint is the actual rate. -/
noncomputable def openThrough : (j : ℕ) → j < nBlk s →
    (X × Z → QComp (Circuit M) A B α) → QComp (Circuit M) A B α
  | 0, h, k => openRound π (atBlock s 0 h) (bs.getD 0 0, 0) k
  | j+1, h, k => openThrough j (by omega) fun t ↦
      openRound π (atBlock s (j+1) h) (t.1 + bs.getD (j+1) 0, t.2) k

theorem openThrough_disc (j : ℕ) (hj : j < nBlk s) {T : Finset Slot}
    (k : X × Z → QComp (Circuit M) A B α) (hk : ∀ x, Disc (k x) T) :
    Disc (openThrough π s bs j hj k) T := by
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

variable (mat : Mat) (y : Round → X) (f : JointKey) (hi : Function.Injective (capAt mat π y f))
include hi

theorem openThrough_erases (j : ℕ) (hj : j < nBlk s) (k : X × Z → QComp (Circuit M) A B α)
    {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (assignment y f)
      (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj))) z) :
    Erases (frozen mat π y f) (assignment y f) (openThrough π s (bl mat y s) j hj k) z := by
  induction j generalizing k with
  | zero => exact openRound_erases π mat y f hi (atBlock s 0 hj) hk
  | succ j ih =>
    rw [openThrough]
    refine ih _ _ ?_
    have he : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [he]
    exact openRound_erases π mat y f hi (atBlock s (j+1) hj) hk

/-- Exact erasure on every canonical path, including all seven `WOTS_PK` blocks and the
three `FORS_ROOTS` blocks. No injectivity of the `k` or `k'` inputs is required. -/
theorem openPath_erases (k : X → QComp (Circuit M) A B α)
    {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (assignment y f) (k (y (lastR s))) z) :
    Erases (frozen mat π y f) (assignment y f)
      (openThrough π s (bl mat y s) (nBlk s - 1) (by have := nBlk_pos s; omega) fun t ↦ k t.1) z :=
  openThrough_erases π s mat y f hi _ _ _ hk

end leanSphincs.QuantumGame.Qrpm.Paths
