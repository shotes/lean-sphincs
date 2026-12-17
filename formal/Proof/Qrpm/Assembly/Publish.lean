module

public import Proof.Quantum.Stopped.Publish
public import Proof.Quantum.Stopped.CoupleFresh
public import Proof.Quantum.Hybrid.Mismatch
public import Proof.Qrpm.Assembly.Freeze

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Paths

open QuantumBridge Security Security.Graph Stopped _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable [Params]

/-- Two key functions tagged separately from the independent outputs of the structural rounds. -/
abbrev Slot := Round ⊕ (X ⊕ X)

abbrev Val : Slot → Type
  | .inl _ => X
  | .inr _ => Z

def assignment (y : Round → X) (f : JointKey) : (i : Slot) → Val i
  | .inl r => y r
  | .inr x => f x

abbrev Circuit (M : Type) := tmplSpec X Z Slot Val M (fun _ ↦ True)

variable {M : Type} {A B : QReg} {α : Type}

/-- Read one coordinate and record its label. Address selection can depend on everything
returned by earlier reveals, without receiving the table of unvisited keys. -/
noncomputable def peek (i : Slot) (k : Val i → QComp (Circuit M) A B α) : QComp (Circuit M) A B α :=
  revealThen _ {i} fun r ↦ k (r.1 ⟨i, Finset.mem_singleton_self _⟩)

theorem peek_erases {v : (i : Slot) → Val i} {L : Hw X Z} (i : Slot)
    {k : Val i → QComp (Circuit M) A B α} {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases L v (k (v i)) z) : Erases L v (peek i k) z :=
  Erases.reveal {i} (fun u ↦ k (u ⟨i, Finset.mem_singleton_self _⟩)) hk

theorem peek_disc (i : Slot) {k : Val i → QComp (Circuit M) A B α} {T : Finset Slot}
    (h : ∀ v, Disc (k v) T) : Disc (peek i k) T :=
  disc_revealThen _ _ _ fun _ ↦ disc_mono _ Finset.subset_union_left (h _)

variable (π : Equiv.Perm (X × Z))

/-- Open a structural round at a known entrance. The second key is queried at the actual
intermediate rate. The capacity uses both key values; the `h` cell is the shifted output. -/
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
    {T : Finset Slot} (h : ∀ w, Disc (k w) T) : Disc (openRound π r s k) T := by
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

variable (mat : Mat) (y : Round → X) (f : JointKey)

private theorem stored_port {t : X ⊕ X} (ht : t ∈ ports mat π y f) :
    stored (rows mat π y f) t = some (f t) := by
  refine Couple.lookup_of_fits (expose_graph _ f) (Couple.mem_scanCells.mpr ?_)
  exact ⟨(t, f t), List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

theorem program_k (r : Round) :
    ProgOf (frozen mat π y f) (.programK (xp mat y r) (f (.inl (xp mat y r)))) :=
  stored_port π mat y f (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, by simp, rfl⟩)))

theorem program_k' (r : Round) :
    ProgOf (frozen mat π y f) (.programK' (midAt mat π y f r).1 (f (.inr (midAt mat π y f r).1))) :=
  stored_port π mat y f (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r, by simp, rfl⟩)))

theorem program_h (hi : Function.Injective (capAt mat π y f)) (r : Round) :
    ProgOf (frozen mat π y f) (.programH (capAt mat π y f r) (y r - (midAt mat π y f r).1)) := by
  have h : ∃ i, capAt mat π y f i = capAt mat π y f r := ⟨r, rfl⟩
  simp only [ProgOf, frozen, installed, dite_eq_left h, hi h.choose_spec]

theorem openRound_erases (hi : Function.Injective (capAt mat π y f)) (r : Round)
    {k : X × Z → QComp (Circuit M) A B α} {z : QComp (hwReadSpec X Z Unit) A B α}
    (hk : Erases (frozen mat π y f) (assignment y f) (k (y r, capAt mat π y f r)) z) :
    Erases (frozen mat π y f) (assignment y f)
      (openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k) z := by
  refine peek_erases _ (peek_erases _ (peek_erases _ ?_))
  refine Erases.program (Erases.program (Erases.program hk _ trivial ?_) _ trivial ?_) _ trivial ?_
  · exact program_h π mat y f hi r
  · exact program_k' π mat y f r
  · have h := program_k π mat y f r
    unfold xp at h
    rw [← entr_fst mat π (keys f).1 (keys f).2] at h
    exact h

end leanSphincs.QuantumGame.Qrpm.Paths
