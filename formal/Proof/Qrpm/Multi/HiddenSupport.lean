module

public import Proof.Qrpm.Multi.Hidden
public import Proof.Qrpm.Multi.Transfer
public import Proof.Qrpm.Multi.RecordSafe
public import Proof.Qrpm.Assembly.PathReady
public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrom.Multi.SafeSeq

@[expose] public section

/-!
# The support witness of the linked program

Every observed query of the realized linked program `programmedₙ`, from the empty hardware and
record, sees a book on which every user's projection is guarded (`programmedₙ_safe`), hence
witnessed (`programmedₙ_support`: the hypothesis `SupportWitness` of the grouped hybrid and the
contact mass). One record set and one hardware memory are shared; the structural keys are shared
and may be recorded by any user.

* `install_safe_any`, `setup_safe_any`: a user's installation and setup have no sponge or read
  query, so they are safe for every invariant; the setup ends ready from a record inside the
  public part `Seen []`.
* `settled_transport`, `ready_transport`: a user's readiness survives hardware growth and records
  that add no private coordinate of that user (the keys are in every `Seen`).
* `setupPrefix_safe`: the users' setups in order, each in its lane, end with every user ready.
* `issueₙ_safe`: a request of user `u` keeps every user ready and guards every query; other users
  only see hardware growth and no new private record.
* `programmedₙ_safe`: setup, tagged template and verdict, globally guarded.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.StaticWave.GraphSigner
  _root_.leanSphincs.QuantumBridge _root_.leanSphincs.Spec _root_.leanSphincs.Security
  _root_.leanSphincs.Security.GraphView _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly IPFunctor Private Stopped
  _root_.leanSphincs.QuantumGame.StaticWave.Support
open Qrom.Assembly.Chunks (shakeBytes_profile)
open scoped Classical

/-! ## One user: setup for every invariant, readiness transport -/

section user

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (B : QReg) (y : @Round p.params → X) (f : JointKey)

theorem batch_safe_any {I : Book X Z (@Joint.Coord p.params) → Prop}
    {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    (ls : List (@Position p.params)) (hls : letI := p.params; ∀ s ∈ ls, s ∈ pathRows g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe I (growth π (material p P T) y f (shakeBytes_profile p) bs d ls)
      (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
        (batch (emit (M := M) π p P T B) ls)) d := by
  let _ := p.params
  induction ls generalizing d with
  | nil => exact ⟨hd, fun _ h ↦ h.resolve_right List.not_mem_nil⟩
  | cons i ls ih =>
    obtain ⟨hn,hs⟩ := install_needs p P T hg (hls i List.mem_cons_self)
    refine Support.seq (emit_safe π p P T B y f i hd hn hs key_mem_Seen) fun _ e h ↦ ?_
    refine (ih (fun s hs ↦ hls s (List.mem_cons_of_mem _ hs)) h.2.2).mono fun z hz ↦ ⟨hz.1, ?_⟩
    intro r hr
    apply hz.2
    rcases hr with hr | hr
    · exact .inl (hr.kept h.1)
    · rcases List.mem_cons.mp hr with he | he
      · exact .inl (h.2.1 r (.inr he))
      · exact .inr he

/-- **An installation is safe for every invariant**: it has no sponge or read query. -/
theorem install_safe_any {I : Book X Z (@Joint.Coord p.params) → Prop}
    {bs : List (@Batch p.params)} {d : @Ledger p.params}
    (hd : letI := p.params; settled π (material p P T) y f (shakeBytes_profile p) bs d)
    (g : @Batch p.params) :
    letI := p.params
    Safe I (settled π (material p P T) y f (shakeBytes_profile p) (g :: bs))
      (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
        (install (M := M) π p P T B g)) d := by
  let _ := p.params
  refine (batch_safe_any π p P T B y f (bs := g :: bs) List.mem_cons_self _ (fun _ h ↦ h)
    (hd.1.trans (seen_cons _))).mono fun e he ↦ ⟨he.1, ?_⟩
  intro g' hg r hr
  rcases List.mem_cons.mp hg with rfl | hg
  · exact he.2 _ (.inr hr)
  · exact he.2 _ (.inl (hd.2 _ hg _ hr))

/-- **A user's setup ends ready**, for every invariant, from a record inside the public part. -/
theorem setup_safe_any {I : Book X Z (@Joint.Coord p.params) → Prop} {d : @Ledger p.params}
    (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) []) :
    letI := p.params
    Safe I (ready π (material p P T) y f (shakeBytes_profile p))
      (Pruning.setup π p P T y f M) d := by
  let _ := p.params
  unfold Pruning.setup
  refine Safe.bind₂ (Q := settled π (material p P T) y f (shakeBytes_profile p) []) ?_
    fun _ e he ↦ Safe.bind₂ (install_safe_any π p P T U y f he none) fun _ e' he' ↦ ?_
  · refine Support.fetch _ ?_
    exact ⟨Finset.union_subset hd (boundary_need_subset p), fun _ h ↦ by cases h⟩
  · refine Support.fetch _ ?_
    exact ⟨[none], List.mem_cons_self,
      Finset.union_subset he'.1 (schedule_initial_need p P T List.mem_cons_self), he'.2⟩

variable [Params] {π} {mat : Mat} {y' : Paths.Round → X} {f} {hsb : shakeBytes = 20480}

/-- **Readiness survives hardware growth and records without new private coordinates.** -/
theorem settled_transport {bs : List Batch} {d e : Ledger}
    (h : settled π mat y' f hsb bs d) (hk : HwKept d.1 e.1) (he : PrivKept d e) :
    settled π mat y' f hsb bs e := by
  refine ⟨fun s hs ↦ ?_, fun g hg r hr ↦ (h.2 g hg r hr).kept hk⟩
  by_cases hn : NonKey s
  · exact h.1 (he s hn hs)
  · simp only [NonKey, not_forall, not_not] at hn
    obtain ⟨x, rfl⟩ := hn
    exact key_mem_Seen x

theorem ready_transport {d e : Ledger} (h : ready π mat y' f hsb d) (hk : HwKept d.1 e.1)
    (he : PrivKept d e) : ready π mat y' f hsb e := by
  obtain ⟨bs, hb, hs⟩ := h
  exact ⟨bs, hb, settled_transport hs hk he⟩

end user

/-! ## All users -/

section global

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n P : ℕ}
  (A : Fin n → Word) (w : @World p.params n)

/-- Every user's projection is ready. -/
def ReadyAll (d : Book X Z (@Coord p.params n)) : Prop :=
  letI := p.params
  ∀ i, ready π (matsAt p A w i) (ys w i) (fs w) (shakeBytes_profile p) (projBook i d)

/-- The first `k` users are ready, the others have recorded only public coordinates. -/
def SetupInv (k : ℕ) (d : Book X Z (@Coord p.params n)) : Prop :=
  letI := p.params
  (∀ i : Fin n, i.val < k →
    ready π (matsAt p A w i) (ys w i) (fs w) (shakeBytes_profile p) (projBook i d)) ∧
  ∀ i : Fin n, k ≤ i.val → (projBook i d).2 ⊆ Seen (shakeBytes_profile p) []

private theorem safe_seqUnit {S Mm : Type} [DecidableEq S] [Fintype Mm] [DecidableEq Mm]
    {I : Book X Z S → Prop} :
    ∀ {m : ℕ} {g : Fin m → QComp (recHwSpec X Z S Mm) U U Unit} {J : ℕ → Book X Z S → Prop},
    (∀ (u : Fin m) e, J u.val e → Safe I (J (u.val + 1)) (g u) e) →
    ∀ {d}, J 0 d → Safe I (J m) (Multi.Shared.seqUnit m g) d
  | 0, _, _, _, _, hd => hd
  | m + 1, g, J, hg, d, hd => by
    refine Safe.bind₂ (hg 0 d hd) fun _ e he ↦ ?_
    exact safe_seqUnit (g := fun u ↦ g u.succ) (J := fun k ↦ J (k + 1))
      (fun u e he ↦ hg u.succ e he) he

/-- **The users' setups in order** leave every user ready, from the empty record. -/
theorem setupPrefix_safe :
    letI := p.params
    Safe (Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p))
      (ReadyAll π p A w) (setupPrefix (M := M) π p A w) (hwEmpty X Z, ∅) := by
  let _ := p.params
  refine (safe_seqUnit (I := Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p))
    (J := SetupInv π p A w) (d := (hwEmpty X Z, ∅))
    (g := fun i ↦ liftRₙ i (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M))
    (fun u e he ↦ ?_) ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun i _ s hs ↦ absurd (mem_projBook.mp hs) (Finset.notMem_empty _)⟩).mono
    fun e he i ↦ he.1 i i.isLt
  · have hl : Safe (fun _ ↦ False)
        (ready π (matsAt p A w u) (ys w u) (fs w) (shakeBytes_profile p))
        (Pruning.setup π p (A u) (table w u) (ys w u) (fs w) M) ((lane u).book e) := by
      rw [(lane u).book_eq (fun s ↦ lane_emb u s)]
      exact setup_safe_any π p (A u) (table w u) (ys w u) (fs w) (he.2 u le_rfl)
    refine (lane u).safe_liftR (fun _ _ h ↦ h.elim) (fun e' hx hr ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩)
      _ ((lane u).ext_refl e) hl
    · rw [(lane u).book_eq (fun s ↦ lane_emb u s)] at hr
      by_cases hiu : i = u
      · subst hiu; exact hr
      · have hne : (lane u).user ≠ i := fun h ↦ hiu h.symm
        exact ready_transport (he.1 i (by omega)) hx.1
          ((lane u).privKept_ext (fun s ↦ lane_emb u s) hx hne)
    · have hne : (lane u).user ≠ i := fun h ↦ by
        have : i.val = u.val := congrArg Fin.val h.symm
        omega
      intro s hs
      by_cases hn : NonKey s
      · exact he.2 i (by omega) ((lane u).privKept_ext (fun s ↦ lane_emb u s) hx hne s hn hs)
      · simp only [NonKey, not_forall, not_not] at hn
        obtain ⟨x, rfl⟩ := hn
        exact key_mem_Seen x

variable (R : Fin n → Bases) (us : Req → Mark M)

/-- **A request of user `u` keeps every user ready** and guards every query. -/
theorem issueₙ_safe (u : Fin n) (m : Req) (E : QReg) {e : Book X Z (@Coord p.params n)}
    (he : ReadyAll π p A w e) :
    letI := p.params
    Safe (Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p)) (ReadyAll π p A w)
      (realizeT w (issueₙ π p A (dataₙ p A w) R us u m E)) e := by
  let _ := p.params
  have hb := (lane u).book_eq (fun s ↦ lane_emb u s)
  have hl : Safe (guarded π (matsAt p A w u) (ys w u) (fs w) (shakeBytes_profile p))
      (ready π (matsAt p A w u) (ys w u) (fs w) (shakeBytes_profile p))
      (realizeT (restrict w u) (publishSign π p (A u) (dataₙ p A w u).1 (R u) us m E))
      ((lane u).book e) := by
    rw [hb, publishSign_congr π p (A u) (R u) us (dataₙ_slot p A w u), restrict_eq w u]
    exact sign_safe π p (A u) (table w u) (R u) us E (ys w u) (fs w) m (he u)
  have hoth : ∀ e', (lane u).Ext e e' → ∀ i, u ≠ i →
      ready π (matsAt p A w i) (ys w i) (fs w) (shakeBytes_profile p) (projBook i e') :=
    fun e' hx i hi ↦ ready_transport (he i) hx.1
      ((lane u).privKept_ext (fun s ↦ lane_emb u s) hx hi)
  unfold issueₙ
  rw [realizeT_liftₙ]
  refine (lane u).safe_liftR (fun e' hx hg i ↦ ?_) (fun e' hx hr i ↦ ?_) _ ((lane u).ext_refl e) hl
  · by_cases hiu : u = i
    · subst hiu; rwa [hb] at hg
    · exact ready_guarded _ _ _ _ _ _ (hoth e' hx i hiu)
  · by_cases hiu : u = i
    · subst hiu; rwa [hb] at hr
    · exact hoth e' hx i hiu

variable {b : Adversary n P Parallel.Rpm}

/-- **The linked program guards every observed query**, from the empty hardware and record. -/
theorem programmedₙ_safe :
    letI := p.params
    Safe (Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p)) (fun _ ↦ True)
      (realizeT w (programmedₙ π p A R us b)) (hwEmpty X Z, ∅) := by
  let _ := p.params
  have hq : ∀ e, ReadyAll π p A w e →
      Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p) e :=
    fun e he i ↦ ready_guarded _ _ _ _ _ _ (he i)
  unfold programmedₙ
  rw [realizeT_bind₂, setup_return]
  refine (congrArg (fun z ↦ Safe (Guardedₙ π (matsAt p A w) (ys w) (fs w) (shakeBytes_profile p))
    (fun _ ↦ True) z (hwEmpty X Z, ∅)) (QuantumComp₂.bind_assoc _ _ _)).mpr ?_
  refine Safe.bind₂ (setupPrefix_safe π p A w) fun _ e he ↦ ?_
  show Safe _ _ (realizeT w (QuantumComp₂.bind (Keyed.template id (issueₙ π p A (dataₙ p A w) R us)
    (logged (simSerial π b (keyₙ p A (dataₙ p A w))))) fun o ↦ verdictₙ π p A (dataₙ p A w) o)) e
  refine Support.seq (Multi.Shared.safe_template id
    (fun u m E e he ↦ issueₙ_safe π p A w R us u m E he) hq _ he) fun o e' he' ↦ ?_
  unfold verdictₙ
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Support.seq (Support.lifted _ (hq e' he') he') fun _ _ _ ↦ trivial

/-- **The support witness of the linked program.** -/
theorem programmedₙ_support (m₀ : Fin n → M) :
    SupportWitness π p A m₀ (programmedₙ π p A R us b) := fun w ↦
  valid_of_safe π p A ((∅ : Finset (@Coord p.params n)), m₀) w
    (programmedₙ_safe π p A w R us) _

end global

end leanSphincs.QuantumGame.Multi.Qrpm

end
