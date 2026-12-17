module

public import Proof.Qrom.Assembly.TrialScan

@[expose] public section

/-!
# A first signing request of the QROM cut on its clear support

`Cut.request oracle w (issue p P w) m E e u`, the request of the projected game `prunedAt`
(`WindowCut.lean`), factors exactly (`request_eq`) into

* the disclosure of the public data (a record port: lossless, keeps every cell fresh),
* the actual digest scan `scanRun` of the window `window id (base u) (limit p)`,
* the actual continuation `tailRun tr` on the returned transcript (WOTS trials, installation,
  opening, the response and the workspace relabelling), `none` on exhaustion.

On the retained clear support `Cut.retain (clear …) ρ` of a first request, every window cell is
fresh, so the transcript weights are exactly those of the stopped scan of an independent uniform
table (`pay_scanned`), exhaustion included, for both profiles; any continuation bound per
transcript integrates against that law (`pay_request_le`), and in particular against the kept view
(`pay_request_kept_le`, `_standard`, `_automated`). Only the first request of a message is
projected: a repeat runs the request at the recorded word without a new draw.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.Graph Security.PrunedGraph Security.GraphView Concrete Completeness Qrpm.Core Coordinates
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Record ports -/

section record

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M) {B : QReg} {α : Type}

/-- The workspace beside the trivial register of a record port. -/
def recIn (T : Finset S) (B : QReg) : B ≃ (recHwSpec X Z S M).In (.inr T) × B :=
  (Equiv.uniqueProd B Unit).symm

/-- The trivial register of a record port beside the workspace, as the workspace. -/
def recOut (T : Finset S) (B : QReg) : (recHwSpec X Z S M).Out (.inr T) × B ≃ B :=
  Equiv.uniqueProd B Unit

/-- A disclosure, realized at any values, is one call of the record port. -/
theorem run_fetch (f : Fetch D α) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit)) =
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr f.need) B (recIn (X := X) (Z := Z) f.need B)).bind
      fun _ ↦ ((SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B)).frame _).bind
        fun _ ↦ SubInstrument.pure () := by
  have hp : realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (.inr f.need) B (recIn (X := X) (Z := Z) f.need B)).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out (.inr f.need) × B)) (B := B)
            (SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B))).bind fun _ ↦
              QuantumComp₂.pure () := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [run₂_act_bind]
  simp only [run₂_pure]

theorem lossless_fetch (f : Fetch D α) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit))).Lossless := by
  rw [run_fetch]
  exact (lossless_record m₀ _ _).bind fun _ ↦
    ((SubInstrument.lossless_relabel _).frame _).bind fun _ ↦ DSubInstrument.lossless_ret _ _

theorem keeps_fetch (f : Fetch D α) (z : Z) :
    Keeps z ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit))) := by
  rw [run_fetch]
  exact Keeps.bind (fun r σ hσ ↦ fresh_record m₀ _ r _ hσ) fun _ ↦
    Keeps.bind (keeps_frame z _) fun _ ↦ keeps_pure z _

end record

/-! ## The publishing signer -/

section publishing

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (pl : Plan D) (A : PublicParameter) {β : Type} (send : Option Signature → β) {B : QReg}
  (release : Cell → Found → Install DigestResponse Address D Selector.Memory (fun _ ↦ True) B)
  (wN : ℕ)

/-- The signer after the digest scan, on the returned transcript: nothing on exhaustion; on a
landed digest the WOTS trials, the installation and the opening. -/
noncomputable def tailStage (tr : List (Base × HashOutput)) :
    Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (pl.messages (ix a)).next fun d' ↦ runStage (Staged.ask A B) (fun answers ↦
      match allSome answers with
      | none => QuantumComp₂.pure (send none)
      | some f => (release a f).bind fun _ ↦
        (pl.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials A d' a wN)

theorem publishing_eq (n : ℕ) (b : Base) (msg : Message) :
    publishing pl A (Staged.ask A B) send release wN n b msg =
      pl.initial.next fun d ↦ runStage (Staged.ask A B) (tailStage pl A send release wN)
        (search A d msg (window id b n)) := rfl

/-- The disclosure of the public data, run. -/
noncomputable def fetchRun :=
  (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
    (realizeT v (pl.initial.next fun _ ↦ QuantumComp₂.pure () :
      Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit))

/-- **The publishing signer factors through its scan.** -/
theorem run_publishing (n : ℕ) (b : Base) (msg : Message) :
    (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (publishing pl A (Staged.ask A B) send release wN n b msg)) =
    (fetchRun v m₀ pl (B := B)).bind fun _ ↦
      (scanRun v m₀ A (pl.initial.get v) msg (B := B) (window id b n)).bind fun tr ↦
        (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (tailStage pl A send release wN tr)) := by
  rw [publishing_eq, Cut.fetch_bind]
  erw [run₂_bind]
  refine congrArg _ (funext fun _ ↦ ?_)
  rw [runStage_bind, realizeT_bind₂]
  erw [run₂_bind]
  rfl

end publishing

/-! ## The request of the QROM cut -/

theorem scanCutoff_eq (p : Profile) : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by
  cases p <;> rfl

section request

/-- The comparison runtime of the QROM cut: `Staged.oracle`, unfolded (`oracle_eq`). -/
noncomputable abbrev Rt [Params] : QuantumRuntime Staged.Machine :=
  runtimeR (X := DigestResponse) (Z := Address) Staged.empty

theorem oracle_eq [Params] : Staged.oracle = Rt := rfl

variable (p : Profile) (P : Word) (w : @Staged.World p.params) (m : Req) (u : Word) {A E : QReg}
  (e : A ≃ U × E)

/-- The continuation of a request after its scan: the signer's tail, then the workspace. -/
noncomputable def tailRun (tr : List (Base × HashOutput)) :=
  letI := p.params
  Rt.run₂ .instruments (realizeT w
    ((tailStage (Staged.schedule p P (tab w)) (Staged.par p P (tab w)) (Option.map encSignature)
      (fun a f ↦ Staged.install p P (tab w) A (some (a, f))) (2^19) tr).bind fun r ↦
        (QComp.act (A := A) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
          QuantumComp₂.pure r))

/-- The scan of a request at the word `u`. -/
noncomputable def requestScan :=
  letI := p.params
  Rt.run₂ .instruments (realizeT w (scanStage (B := A) (Staged.par p P (tab w))
    (Staged.data p P w) (decMessage m) (window id (base u) (limit p))))

/-- The disclosure of a request. -/
noncomputable def requestFetch :=
  letI := p.params
  Rt.run₂ .instruments (realizeT w ((Staged.schedule p P (tab w)).initial.next
    fun _ ↦ QuantumComp₂.pure () :
      Stage DigestResponse Address _ Selector.Memory (fun _ ↦ True) A Unit))

/-- **Exact factorization of the request of the QROM cut.** -/
theorem request_eq :
    letI := p.params
    Cut.request Rt w (Staged.issue p P w) m E e u =
      (requestFetch p P w (A := A)).bind fun _ ↦
        (requestScan p P w m u (A := A)).bind fun tr ↦ tailRun p P w e tr := by
  let _ := p.params
  unfold Cut.request framed Staged.issue Staged.publishSign
  rw [realizeT_bind₂]
  erw [run₂_bind]
  erw [run_publishing]
  rw [scanCutoff_eq]
  refine (SubInstrument.bind_assoc _ _ _).trans (congrArg _ (funext fun _ ↦ ?_))
  refine (SubInstrument.bind_assoc _ _ _).trans (congrArg _ (funext fun tr ↦ ?_))
  unfold tailRun
  rw [realizeT_bind₂]
  erw [run₂_bind]

end request


/-! ## First requests on the clear support -/

section clear

variable (p : Profile) (P : Word) (w : @Staged.World p.params) (m : Req) (u : Word) {A E : QReg}
  (e : A ≃ U × E)

theorem limit_le (p : Profile) : limit p ≤ 2 ^ 160 := by
  cases p <;> decide

/-- The substate after the disclosure, scanned to the transcript `tr`. -/
noncomputable def scanned (ρ : SubState (A × (@Rt p.params).D))
    (tr : List (Base × HashOutput)) :=
  letI := p.params
  (requestScan p P w m u (A := A)).post ((requestFetch p P w (A := A)).post ρ ()) tr

/-- **The request is its continuation integrated over the actual transcripts.** -/
theorem pay_request (ρ : SubState (A × (@Rt p.params).D)) (V : Resp → ℝ≥0∞) :
    letI := p.params
    pay (Cut.request Rt w (Staged.issue p P w) m E e u) ρ V =
      ∑' tr, pay (tailRun p P w e tr) (scanned p P w m u ρ tr) V := by
  let _ := p.params
  refine (congrArg (fun d ↦ pay d ρ V) (request_eq p P w m u e)).trans ?_
  refine (pay_bind _ _ _ _).trans ?_
  rw [tsum_fintype, Fintype.sum_unique]
  exact pay_bind _ _ _ _

/-- The post-state of a request is the sum, over the actual transcripts, of its continuation's
post-states: any additive functional of the post-state decomposes per transcript. -/
theorem post_request (ρ : SubState (A × (@Rt p.params).D)) (r : Resp) :
    letI := p.params
    ((Cut.request Rt w (Staged.issue p P w) m E e u).post ρ r).matrix =
      ∑' tr, ((tailRun p P w e tr).post (scanned p P w m u ρ tr) r).matrix := by
  let _ := p.params
  rw [DSubInstrument.matrix_post, request_eq]
  erw [DSubInstrument.branch_bind_apply, tsum_fintype, Fintype.sum_unique,
    DSubInstrument.branch_bind_apply]
  rfl

/-- **Unconsumed cells stay fresh through a first request's scan**: a cell fresh before and not
read in the returned transcript is still fresh after the disclosure and the scan. -/
theorem fresh_scanned (ρ : SubState (A × (@Rt p.params).D)) (tr : List (Base × HashOutput))
    {z : Address}
    (hz : letI := p.params
      ∀ q ∈ tr, cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) q.1 ≠ z)
    (hρ : Fresh z ρ.matrix) :
    Fresh z (scanned p P w m u ρ tr).matrix := by
  let _ := p.params
  exact fresh_scan w Staged.empty _ _ _ _ tr hz
    (keeps_fetch (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) w Staged.empty _ z ()
      ρ.matrix hρ)

/-- The cells of the window are distinct. -/
theorem cells_nodup :
    letI := p.params
    ((window id (base u) (limit p)).map
      (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m))).Nodup := by
  let _ := p.params
  rw [show (window id (base u) (limit p)).map
      (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m)) =
      window (Staged.location (Staged.par p P (tab w)) (Staged.data p P w) m) (base u) (limit p) by
    simp only [window, List.map_map]; rfl]
  exact window_nodup (Staged.location_inj _ _ m) _ (limit_le p)

/-- **The clear projection of a first request makes every window cell fresh.** -/
theorem fresh_clear (ρ : SubState (A × (@Rt p.params).D)) (b : Base)
    (hb : b ∈ window id (base u) (limit p)) :
    letI := p.params
    Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b)
      (@Cut.retain (A × (@Rt p.params).D) _ _ (Staged.clear (Staged.par p P (tab w)) (Staged.data p P w) (limit p) A m u)
        ρ).matrix := by
  let _ := p.params
  refine fresh_of_retain (fun a ha ↦ ?_) ρ
  have hz : cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b ∈
      window (Staged.location (Staged.par p P (tab w)) (Staged.data p P w) m) (base u) (limit p) := by
    simp only [window, List.mem_map, id] at hb ⊢
    obtain ⟨i, hi, rfl⟩ := hb
    exact ⟨i, hi, rfl⟩
  simp only [Staged.clear, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_or] at ha
  obtain ⟨h₁, h₂⟩ := ha _ hz
  exact ⟨Option.not_isSome_iff_eq_none.mp h₂, Option.not_isSome_iff_eq_none.mp h₁⟩

/-- **Exact transcript law of a first request on fresh support**: after the disclosure, the
transcripts of the actual scan have exactly the law of the stopped scan of an independent uniform
table on the window, including the exhausted transcript. -/
theorem pay_scanned (ρ : SubState (A × (@Rt p.params).D))
    (hρ : letI := p.params
      ∀ b ∈ window id (base u) (limit p),
        Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b) ρ.matrix)
    (c : List (Base × HashOutput) → ℝ≥0∞) :
    letI := p.params
    ∑' tr, Cut.wt (scanned p P w m u ρ tr) * c tr =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦
        c (grindR digestLands f (window id (base u) (limit p))) := by
  let _ := p.params
  have hf := lossless_fetch (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) (B := A) w Staged.empty
    (Staged.schedule p P (tab w)).initial
  have h := pay_scan_avg (B := A) w Staged.empty (Staged.par p P (tab w)) (Staged.data p P w)
    (decMessage m) (window id (base u) (limit p)) (cells_nodup p P w m u)
    ((requestFetch p P w (A := A)).post ρ ())
    (fun b hb ↦ keeps_fetch (X := DigestResponse) (Z := Address) (good := fun _ ↦ True) w Staged.empty _ _ () ρ.matrix (hρ b hb)) c
  have e1 : (∑' tr, Cut.wt (scanned p P w m u ρ tr) * c tr) =
      pay (requestScan p P w m u (A := A)) ((requestFetch p P w (A := A)).post ρ ()) c := rfl
  have e2 : requestScan p P w m u (A := A) = scanRun (B := A) w Staged.empty
      (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) (window id (base u) (limit p)) :=
    rfl
  have e3 : Cut.wt ((requestFetch p P w (A := A)).post ρ ()) = Cut.wt ρ := wt_post_unit hf ρ
  rw [e1, e2, h, e3]

/-- **Exact weight of each transcript** of a first request on fresh support. -/
theorem wt_scanned (ρ : SubState (A × (@Rt p.params).D))
    (hρ : letI := p.params
      ∀ b ∈ window id (base u) (limit p),
        Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b) ρ.matrix)
    (tr : List (Base × HashOutput)) :
    letI := p.params
    Cut.wt (scanned p P w m u ρ tr) =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦
        if grindR digestLands f (window id (base u) (limit p)) = tr then 1 else 0 := by
  let _ := p.params
  rw [← pay_scanned p P w m u ρ hρ fun t ↦ if t = tr then 1 else 0,
    tsum_eq_single tr fun t ht ↦ by rw [ite_eq_right ht, mul_zero], ite_eq_left rfl, mul_one]

/-- **Domination of a first request by the independent uniform scan.** Any bound of the actual
continuation on each scanned substate integrates against the stopped-scan law of an independent
uniform table on the window. -/
theorem pay_request_le (ρ : SubState (A × (@Rt p.params).D))
    (hρ : letI := p.params
      ∀ b ∈ window id (base u) (limit p),
        Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b) ρ.matrix)
    (V : Resp → ℝ≥0∞) (c : List (Base × HashOutput) → ℝ≥0∞)
    (hc : ∀ tr, pay (tailRun p P w e tr) (scanned p P w m u ρ tr) V ≤
      Cut.wt (scanned p P w m u ρ tr) * c tr) :
    letI := p.params
    pay (Cut.request Rt w (Staged.issue p P w) m E e u) ρ V ≤
      Cut.wt ρ * avg fun f : Base → HashOutput ↦
        c (grindR digestLands f (window id (base u) (limit p))) := by
  let _ := p.params
  rw [pay_request, ← pay_scanned p P w m u ρ hρ c]
  exact tsum_le_tsum hc

/-- The same on the retained clear support of a first request of the cut. -/
theorem pay_request_clear_le (ρ : SubState (A × (@Rt p.params).D)) (V : Resp → ℝ≥0∞)
    (c : List (Base × HashOutput) → ℝ≥0∞)
    (hc : letI := p.params
      ∀ tr, pay (tailRun p P w e tr) (scanned p P w m u
        (@Cut.retain (A × (@Rt p.params).D) _ _ (Staged.clear (Staged.par p P (tab w)) (Staged.data p P w) (limit p) A m u) ρ)
          tr) V ≤
        Cut.wt (scanned p P w m u (@Cut.retain (A × (@Rt p.params).D) _ _ (Staged.clear (Staged.par p P (tab w))
          (Staged.data p P w) (limit p) A m u) ρ) tr) * c tr) :
    letI := p.params
    pay (Cut.request Rt w (Staged.issue p P w) m E e u)
      (@Cut.retain (A × (@Rt p.params).D) _ _ (Staged.clear (Staged.par p P (tab w)) (Staged.data p P w) (limit p) A m u) ρ)
        V ≤
      Cut.wt (@Cut.retain (A × (@Rt p.params).D) _ _ (Staged.clear (Staged.par p P (tab w)) (Staged.data p P w) (limit p) A m u)
        ρ) * avg fun f : Base → HashOutput ↦
          c (grindR digestLands f (window id (base u) (limit p))) :=
  pay_request_le p P w m u e _ (fresh_clear p P w m u ρ) V c hc

theorem digestLands_eq : letI := p.params; digestLands = landedHit := rfl

/-- **The kept view of a first request**: nothing is kept with probability
`(1 - landing) ^ limit p`; otherwise the kept view is uniform. -/
theorem pay_request_kept_le (ρ : SubState (A × (@Rt p.params).D))
    (hρ : letI := p.params
      ∀ b ∈ window id (base u) (limit p),
        Fresh (cell (Staged.par p P (tab w)) (Staged.data p P w) (decMessage m) b) ρ.matrix)
    (V : Resp → ℝ≥0∞) (g : Option (@ForsPrice.View p.params) → ℝ≥0∞)
    (hc : letI := p.params
      ∀ tr, pay (tailRun p P w e tr) (scanned p P w m u ρ tr) V ≤
        Cut.wt (scanned p P w m u ρ tr) *
          g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) :
    letI := p.params
    pay (Cut.request Rt w (Staged.issue p P w) m E e u) ρ V ≤
      Cut.wt ρ * ((1 - ForsPrice.landing) ^ limit p * g none +
        (1 - (1 - ForsPrice.landing) ^ limit p) * avg fun v ↦ g (some v)) := by
  let _ := p.params
  refine (pay_request_le p P w m u e ρ hρ V
    (fun tr ↦ g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) hc).trans_eq ?_
  have hn := (cells_nodup p P w m u).of_map
  have h := avg_kept_landed hn g
  rw [show (window id (base u) (limit p)).length = limit p by simp [window]] at h
  exact congrArg (_ * ·) h

/-- Standard profile: rejection probability `1023/1024` on each of the `2^20` cells. -/
theorem pay_request_kept_standard (P : Word) (w : @Staged.World (Profile.standard).params)
    (ρ : SubState (A × (@Rt (Profile.standard).params).D))
    (hρ : letI := (Profile.standard).params
      ∀ b ∈ window id (base u) (limit .standard),
        Fresh (cell (Staged.par .standard P (tab w)) (Staged.data .standard P w) (decMessage m) b)
          ρ.matrix)
    (V : Resp → ℝ≥0∞) (g : Option (@ForsPrice.View (Profile.standard).params) → ℝ≥0∞)
    (hc : letI := (Profile.standard).params
      ∀ tr, pay (tailRun .standard P w e tr) (scanned .standard P w m u ρ tr) V ≤
        Cut.wt (scanned .standard P w m u ρ tr) *
          g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) :
    letI := (Profile.standard).params
    pay (Cut.request Rt w (Staged.issue .standard P w) m E e u) ρ V ≤
      Cut.wt ρ * ((1023 / 1024) ^ (2 ^ 20) * g none +
        (1 - (1023 / 1024) ^ (2 ^ 20)) * avg fun v ↦ g (some v)) := by
  let _ := (Profile.standard).params
  refine (pay_request_le .standard P w m u e ρ hρ V
    (fun tr ↦ g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) hc).trans_eq ?_
  have hn := (cells_nodup .standard P w m u).of_map
  have h := avg_kept_standard hn g
  rw [show (window id (base u) (limit .standard)).length = 2 ^ 20 by simp [window, limit]] at h
  exact congrArg (_ * ·) h

/-- Automated profile: the single cell always lands; the kept view is uniform. -/
theorem pay_request_kept_automated (P : Word) (w : @Staged.World (Profile.automated).params)
    (ρ : SubState (A × (@Rt (Profile.automated).params).D))
    (hρ : letI := (Profile.automated).params
      ∀ b ∈ window id (base u) (limit .automated),
        Fresh (cell (Staged.par .automated P (tab w)) (Staged.data .automated P w) (decMessage m) b)
          ρ.matrix)
    (V : Resp → ℝ≥0∞) (g : Option (@ForsPrice.View (Profile.automated).params) → ℝ≥0∞)
    (hc : letI := (Profile.automated).params
      ∀ tr, pay (tailRun .automated P w e tr) (scanned .automated P w m u ρ tr) V ≤
        Cut.wt (scanned .automated P w m u ρ tr) *
          g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) :
    letI := (Profile.automated).params
    pay (Cut.request Rt w (Staged.issue .automated P w) m E e u) ρ V ≤
      Cut.wt ρ * avg fun v ↦ g (some v) := by
  let _ := (Profile.automated).params
  refine (pay_request_le .automated P w m u e ρ hρ V
    (fun tr ↦ g (kept digestLands leanSphincs.Quantum.Fibers.outputKept tr)) hc).trans_eq ?_
  have hn := (cells_nodup .automated P w m u).of_map
  exact congrArg (_ * ·) (avg_kept_automated hn (by simp [window, limit]) g)

/-- **Exhaustion.** On a transcript with no landed digest the request answers `none`, with the
whole weight of the scanned substate. -/
theorem pay_tail_none {tr : List (Base × HashOutput)}
    (htr : letI := p.params; accepted digestLands tr = none)
    (σ : SubState (A × (@Rt p.params).D)) (V : Resp → ℝ≥0∞) :
    pay (tailRun p P w e tr) σ V = Cut.wt σ * V none := by
  let _ := p.params
  unfold tailRun tailStage
  rw [htr]
  change pay (Rt.run₂ .instruments ((QComp.act (spec := Staged.Machine) (A := A)
    (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
      QuantumComp₂.pure (none : Resp))) σ V = _
  erw [run₂_act_bind]
  simp only [run₂_pure]
  exact pay_frame_relabel_pure e none σ V

end clear

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
