module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.BookKeep
public import Proof.Qrpm.Assembly.TrialFirst
public import Proof.Qrpm.Assembly.ShadowContactStep

@[expose] public section

/-!
# The book across the record port and the final relabelling of a first request

For the ledger event `bad π p P T y f t j` (memory- and hardwire-blind) and every disclosure `d`:

* **The initial record** `recPost m₀ ρ r = join (rpost (∅, m₀) need ρ r)` of `Trial.scanSum`
  keeps `State` (`state_recPost`) and the grade (`graded_recPost`), and its branches together carry
  at most the predicted mass and the weight of `ρ` (`tsum_predicted_recPost`, `tsum_wt_recPost`).
  `record_reserve`: a reserve bound at every post-state in `State` and graded passes to the sum
  over the record outcomes at `ρ`; `scanSum_reserve` for the scan continuation of `scanSum`.
* **The final relabelling** `tailF` is the continuation at the relabelled state (`tailF_eq`), which
  keeps `State` and the grade and does not raise the predicted mass or the weight;
  `tail_reserve`: a reserve bound for `F r` at every post-state passes to `tailF … F r` at `ρ`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp DbFree)
open scoped Classical ENNReal ComplexOrder

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (m₀ : M) {A : QReg}

/-! ## Masses of memory-blind events across the record port -/

section generic

variable {X₀ Z₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [AddCommGroup X₀] [AddCommGroup Z₀] [Nonempty X₀] [Nonempty Z₀]
  {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N]

/-- **The record port does not raise the potential of an event blind to the memory.** -/
theorem tsum_potential_rec (m₁ : Finset S × N) (C : Finset S)
    (B : Set (HwReg X₀ Z₀ (Finset S × N))) [DecidablePred (· ∈ B)]
    (hB : ∀ s s' : HwReg X₀ Z₀ (Finset S × N), s'.1 = s.1 → s'.2.1 = s.2.1 → s' ∈ B → s ∈ B)
    {σ : Matrix ((recHwSpec X₀ Z₀ S N).In (.inr C) × (runtimeR (X := X₀) (Z := Z₀) m₁).D)
      ((recHwSpec X₀ Z₀ S N).In (.inr C) × (runtimeR (X := X₀) (Z := Z₀) m₁).D) ℂ}
    (hσ : σ.PosSemidef) :
    ∑' r, potential (hwProjector B)
        (((runtimeR (X := X₀) (Z := Z₀) m₁).step (.inr C)).branch r σ) ≤
      potential (hwProjector B) σ := by
  have h := ShadowContact.tsum_potential_branch_le (N := Unit) (ι := Finset S × N)
    B (∅ : Set (Unit × HwReg X₀ Z₀ (Finset S × N)))
    (fun r ↦ ((runtimeR (X := X₀) (Z := Z₀) m₁).step (.inr C)).branch r)
    (recKraus (X := X₀) (Z := Z₀) C) (fun r ↦ recStep_branch (X := X₀) (Z := Z₀) C r)
    (sum_recKraus (X := X₀) (Z := Z₀) C) (fun _ _ _ _ ↦ Iff.rfl)
    (fun r a a' hK _ hc ↦ by
      obtain ⟨⟨⟩, s⟩ := a
      obtain ⟨⟨⟩, s'⟩ := a'
      obtain ⟨h1, h2⟩ := Trial.kraus_rec hK
      exact hB s s' h1 h2 hc) hσ
  have h0 : diagMass (∅ : Set (Unit × HwReg X₀ Z₀ (Finset S × N))) σ = 0 := by
    simp [diagMass]
  rwa [h0, add_zero] at h

end generic

section mass

variable {p}

/-- **The record port does not raise the mass of an event blind to the memory.** -/
theorem tsum_mass_rpost (m₁ : Finset (@Joint.Coord p.params) × M)
    (C : Finset (@Joint.Coord p.params)) (B : Set (Store p M))
    (hB : ∀ s s' : Store p M, s'.1 = s.1 → s'.2.1 = s.2.1 → s' ∈ B → s ∈ B)
    (ρ : SubState (A × Store p M)) :
    ∑' r, Cut.mass B (Trial.join (Trial.rpost m₁ C ρ r)) ≤ Cut.mass B ρ := by
  have e (r : Finset (@Joint.Coord p.params) × M) :
      Cut.mass B (Trial.join (Trial.rpost m₁ C ρ r)) =
        potential (hwProjector B)
          (((runtimeR (X := X) (Z := Z) m₁).step (.inr C)).branch r
            (callInput (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) C A)
              (runtimeR (X := X) (Z := Z) m₁).D ρ.matrix)) := by
    rw [Cut.mass_diag, Trial.diag_join_snd, ← Cut.mass_diag (A := QReg.of (Unit × A))]
    exact QuantumRuntime.potential_queryStep (runtimeR (X := X) (Z := Z) m₁) (hwProjector B)
      (.inr C) A (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) C A) r ρ.matrix
  simp only [e]
  refine (tsum_potential_rec m₁ C B hB
    (posSemidef_callInput (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) C A)
      ρ.posSemidef)).trans_eq ?_
  exact QuantumRuntime.potential_callInput (D := (runtimeR (X := X) (Z := Z) m₁).D)
    (hwProjector B) (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) C A) ρ.matrix

end mass

/-! ## The ledger event is blind to the memory and the hardwire -/

theorem bad_blind {j : @Journal p.params} {d : Multiset (@Security.ForsPrice.View p.params)}
    (s s' : Store p M) (h1 : s'.1 = s.1) (hs : s' ∈ bad (M := M) π p P T y f t j d) :
    s ∈ bad (M := M) π p P T y f t j d := by
  obtain ⟨D, W, m⟩ := s
  obtain ⟨D', W', m'⟩ := s'
  change D' = D at h1
  subst h1
  exact mem_bad_blind.1 hs

/-! ## The initial record -/

section record

local notation "Co" => @Paths.Joint.Coord p.params

/-- The post-state of the initial record port of a first request. -/
noncomputable abbrev recPost (ρ : SubState (A × Store p M)) (r : Finset Co × M) :
    SubState (A × Store p M) :=
  letI := p.params
  Trial.join (Trial.rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need ρ r)

variable {π p P T y f t m₀}

theorem dsupp_recPost {G : Set (Store p M)} (hG : DbFree G) {ρ : SubState (A × Store p M)}
    (hρ : DSupp G ρ.matrix) (r : Finset Co × M) :
    DSupp G (recPost p P T m₀ ρ r).matrix :=
  Trial.dsupp_join (Qrom.Assembly.Trial.dsupp_record ((∅ : Finset Co), m₀) hG _ r _ hρ)

theorem supp_hw_recPost {Q : Set (Store p M)} (hQ : ∀ s s' : Store p M, s.2.1 = s'.2.1 → s ∈ Q → s' ∈ Q)
    {ρ : SubState (A × Store p M)} (hρ : Supp Q ρ.matrix) (r : Finset Co × M) :
    Supp Q (recPost p P T m₀ ρ r).matrix :=
  Trial.supp_join (Trial.supp_rpost _ _ r (fun s' s _ e hs ↦ hQ s s' e.symm hs) hρ)

/-- **The record port keeps the book state.** -/
theorem state_recPost {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ) (r : Finset Co × M) :
    State π p P T y f t bs L (recPost p P T m₀ ρ r) where
  safe := supp_hw_recPost (fun s s' e hs ↦ by
    change Deploy.SafeW π p P T y f bs s'.2.1; rw [← e]; exact hs) h.safe r
  total := dsupp_recPost (fun s s' hs h1 _ ↦ by
    change NoBotDb s'.1; rw [h1]; exact hs) h.total r
  fixed := by
    refine ⟨?_, supp_hw_recPost (Q := {s | OffW (reg π p P T y t) s.2.1})
      (fun s s' e hs ↦ by change OffW _ s'.2.1; rw [← e]; exact hs) h.fixed.2 r⟩
    have hd : DSupp (Triple.secSet3 _ (reg π p P T y t) t) ρ.matrix :=
      (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext h.fixed.1)
    exact congrArg SubState.matrix ((Qrom.Assembly.Trial.ecut_eq_iff _ _).mpr
      (dsupp_recPost (fun s s' hs h1 _ ↦ by
        change Triple.SecEvent3 _ t s'.1; rw [h1]; exact hs) hd r))
  reads := dsupp_recPost (Trial.dbFree_pageD π L) h.reads r

/-- **The record port keeps the grade.** -/
theorem graded_recPost {n : ℕ} {ρ : SubState (A × Store p M)}
    (h : Trial.Graded π p (material p P T) y f n ρ) (r : Finset Co × M) :
    Trial.Graded π p (material p P T) y f n (recPost p P T m₀ ρ r) :=
  Trial.grade_join π p (material p P T) y f
    (Trial.grade_rpost ((∅ : Finset Co), m₀) π p (material p P T) y f _ r h)

theorem tsum_wt_recPost (ρ : SubState (A × Store p M)) :
    ∑' r, wt (recPost p P T m₀ ρ r) ≤ wt ρ :=
  (tsum_le_tsum fun _ ↦ (Trial.wt_join _).le).trans (Trial.tsum_wt_rpost _ _ ρ)

/-- **The branches of the record port carry at most the predicted mass of `ρ`**, at every
disclosure, for every event family blind to everything but the databases. -/
theorem tsum_predicted_recPostB (E : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hE : ∀ d (s s' : Store p M), s'.1 = s.1 → s' ∈ E d → s ∈ E d)
    (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ) (ρ : SubState (A × Store p M)) :
    letI := p.params
    ∑' r, Cut.predicted E d n (recPost p P T m₀ ρ r) ≤ Cut.predicted E d n ρ := by
  let _ := p.params
  unfold Cut.predicted Cut.forecast
  rw [← avg_tsum]
  exact avg_mono fun _ ↦ tsum_mass_rpost _ _ _ (fun s s' h1 _ hs ↦ hE _ s s' h1 hs) ρ

/-- **The branches of the record port carry at most the predicted mass of `ρ`**, at every
disclosure. -/
theorem tsum_predicted_recPost (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ) (ρ : SubState (A × Store p M)) :
    letI := p.params
    ∑' r, Cut.predicted (bad (M := M) π p P T y f t j) d n (recPost p P T m₀ ρ r) ≤
      Cut.predicted (bad (M := M) π p P T y f t j) d n ρ :=
  tsum_predicted_recPostB _ (fun _ s s' h1 hs ↦ bad_blind π p P T y f t s s' h1 hs) d n ρ

/-- **The reserve passes the record port**: a reserve bound at every post-state in `State` and
graded gives the bound of the sum over the record outcomes at `ρ`. -/
theorem record_reserveB {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hB : ∀ d (s s' : Store p M), s'.1 = s.1 → s' ∈ B d → s ∈ B d)
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞) (G : SubState (A × Store p M) → ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      G σ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
        Cut.reserve (Cut.predicted B d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    (∑' r, G (recPost p P T m₀ ρ r)) ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted B d s ρ) (c * wt ρ) (wt ρ) k ε) := by
  let _ := p.params
  refine (Cut.reserve_tsum fun r ↦ hG _ (state_recPost hS r) (graded_recPost hg r)).trans
    (Cut.reserve_mono (tsum_predicted_recPostB B hB d s ρ) ?_ (tsum_wt_recPost ρ) le_rfl le_rfl)
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_wt_recPost ρ)

/-- **The reserve passes the record port**: a reserve bound at every post-state in `State` and
graded gives the bound of the sum over the record outcomes at `ρ`. -/
theorem record_reserve {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (j : @Journal p.params) (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞) (G : SubState (A × Store p M) → ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      G σ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
        Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    (∑' r, G (recPost p P T m₀ ρ r)) ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s ρ) (c * wt ρ) (wt ρ) k ε) :=
  record_reserveB _ (fun _ s s' h1 hs ↦ bad_blind π p P T y f t s s' h1 hs) d s c k ε G hG hS hg

/-- **The reserve passes the record port of `Trial.scanSum`**: the bound for the scan
continuation at every post-state in `State` and graded gives the bound of `scanSum` at `ρ`. -/
theorem scanSum_reserveB (us : Req → Mark M) (m : Req) (w : Word) {E : QReg} (e : A ≃ U × E)
    (pr : Bool) (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hB : ∀ d (s s' : Store p M), s'.1 = s.1 → s' ∈ B d → s ∈ B d)
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      (letI := p.params; Trial.scanV ((∅ : Finset Co), m₀) π (Trial.dinp p P T y f m) (us m) digestLands pr
        (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
        (fun tr σ' ↦ Trial.vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f)
          (Trial.contR π p P T us m tr)) (Trial.tailF p T y f m₀ e F) σ') σ) ^ (2⁻¹ : ℝ) ≤
      (letI := p.params;
        Cut.reserve (Cut.predicted B d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.scanSum π p P T y f us m₀ m w e pr F ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted B d s ρ) (c * wt ρ) (wt ρ) k ε) :=
  record_reserveB B hB d s c k ε _ hG hS hg

/-- **The reserve passes the record port of `Trial.scanSum`**: the bound for the scan
continuation at every post-state in `State` and graded gives the bound of `scanSum` at `ρ`. -/
theorem scanSum_reserve (us : Req → Mark M) (m : Req) (w : Word) {E : QReg} (e : A ≃ U × E)
    (pr : Bool) (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (j : @Journal p.params) (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      (letI := p.params; Trial.scanV ((∅ : Finset Co), m₀) π (Trial.dinp p P T y f m) (us m) digestLands pr
        (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
        (fun tr σ' ↦ Trial.vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f)
          (Trial.contR π p P T us m tr)) (Trial.tailF p T y f m₀ e F) σ') σ) ^ (2⁻¹ : ℝ) ≤
      (letI := p.params;
        Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.scanSum π p P T y f us m₀ m w e pr F ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s ρ) (c * wt ρ) (wt ρ) k ε) :=
  scanSum_reserveB us m w e pr F _ (fun _ s s' h1 hs ↦ bad_blind π p P T y f t s s' h1 hs)
    d s c k ε hG hS hg

/-- `scanSum_reserve` on states fresh at the scan cells: the record port keeps the freshness. -/
theorem scanSum_fresh_reserveB (us : Req → Mark M) (m : Req) (w : Word) {E : QReg}
    (e : A ≃ U × E) (pr : Bool) (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hB : ∀ d (s s' : Store p M), s'.1 = s.1 → s' ∈ B d → s ∈ B d)
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      QuerySupportedOn Prod.snd
        (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
        σ.matrix →
      (letI := p.params; Trial.scanV ((∅ : Finset Co), m₀) π (Trial.dinp p P T y f m) (us m)
        digestLands pr (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
        (fun tr σ' ↦ Trial.vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f)
          (Trial.contR π p P T us m tr)) (Trial.tailF p T y f m₀ e F) σ') σ) ^ (2⁻¹ : ℝ) ≤
      (letI := p.params;
        Cut.reserve (Cut.predicted B d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    (hfresh : QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
      ρ.matrix) :
    Trial.scanSum π p P T y f us m₀ m w e pr F ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted B d s ρ) (c * wt ρ) (wt ρ) k ε) := by
  let _ := p.params
  refine (Cut.reserve_tsum fun r ↦ hG _ (state_recPost hS r) (graded_recPost hg r)
    (Trial.supp_join (Trial.freshAll_rpost ((∅ : Finset Co), m₀) _ r _ hfresh))).trans
    (Cut.reserve_mono (tsum_predicted_recPostB B hB d s ρ) ?_ (tsum_wt_recPost ρ) le_rfl le_rfl)
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_wt_recPost ρ)

/-- `scanSum_reserve` on states fresh at the scan cells: the record port keeps the freshness. -/
theorem scanSum_fresh_reserve (us : Req → Mark M) (m : Req) (w : Word) {E : QReg}
    (e : A ≃ U × E) (pr : Bool) (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    {bs : List (@Batch p.params)} {L : List Trial.Call} {n : ℕ}
    (j : @Journal p.params) (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (A × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      QuerySupportedOn Prod.snd
        (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
        σ.matrix →
      (letI := p.params; Trial.scanV ((∅ : Finset Co), m₀) π (Trial.dinp p P T y f m) (us m)
        digestLands pr (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
        (fun tr σ' ↦ Trial.vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f)
          (Trial.contR π p P T us m tr)) (Trial.tailF p T y f m₀ e F) σ') σ) ^ (2⁻¹ : ℝ) ≤
      (letI := p.params;
        Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    (hfresh : QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
      ρ.matrix) :
    Trial.scanSum π p P T y f us m₀ m w e pr F ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s ρ) (c * wt ρ) (wt ρ) k ε) :=
  scanSum_fresh_reserveB us m w e pr F _ (fun _ s s' h1 hs ↦ bad_blind π p P T y f t s s' h1 hs)
    d s c k ε hG hS hg hfresh

end record

/-! ## The final relabelling -/

section tail

local notation "Co" => @Paths.Joint.Coord p.params

variable {E : QReg} (e : A ≃ U × E)

/-- The final relabelling of a first request as a local operation. -/
noncomputable abbrev tailOp : LocalSig.instruments.{0}.Op A :=
  ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel e⟩

/-- The relabelled state. -/
noncomputable abbrev tailPost (ρ : SubState (A × Store p M)) :
    SubState (QReg.of (U × E) × Store p M) :=
  ((LocalSig.Interp.instruments (tailOp e)).frame (QReg.of (Store p M))).post ρ ()

variable {p}

/-- **`tailF` is the continuation at the relabelled state.** -/
theorem tailF_eq {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) (r : Resp) (ρ : SubState (A × Store p M)) :
    Trial.tailF p T y f m₀ e F r ρ = F r (tailPost p e ρ) := by
  unfold Trial.tailF
  refine (Trial.val_primBind (R := runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)) (tailOp e)
    (fun _ ↦ QuantumComp₂.pure r) hF ρ).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (tailOp e)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  exact Trial.val_pure (R := runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)) _ hF _

variable {π P T y f t}

/-- **The relabelling keeps the book state.** -/
theorem state_tailPost {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ) :
    State π p P T y f t bs L (tailPost p e ρ) where
  safe := supp_hw_of_keepsD (keepsD_prim p (tailOp e) ρ ()) (fun s s' e hs ↦ by
    change Deploy.SafeW π p P T y f bs s'.2.1; rw [← e]; exact hs) h.safe
  total := keepsD_prim p (tailOp e) ρ () _ h.total
  fixed := inv3_of_keepsD (keepsD_prim p (tailOp e) ρ ()) _ t h.fixed
  reads := keepsD_prim p (tailOp e) ρ () _ h.reads

/-- **The relabelling keeps the grade.** -/
theorem graded_tailPost {n : ℕ} {ρ : SubState (A × Store p M)}
    (h : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.Graded π p (material p P T) y f n (tailPost p e ρ) :=
  graded_prim π p P T y f (tailOp e) () h

theorem wt_tailPost_le (ρ : SubState (A × Store p M)) : wt (tailPost p e ρ) ≤ wt ρ := by
  let _ : ∀ i, Fintype ((LocalSig.instruments.next (tailOp e) i).carrier ×
      (QReg.of (Store p M)).carrier) :=
    fun _ ↦ inferInstanceAs (Fintype ((QReg.of (U × E)).carrier × Store p M))
  exact (le_tsum (fun i ↦ wt (((LocalSig.Interp.instruments (tailOp e)).frame
    (QReg.of (Store p M))).post ρ i)) ()).trans (sumPost _ ρ)

/-- The relabelling does not raise the predicted mass of any event family. -/
theorem predicted_tailPost_leB (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ) (ρ : SubState (A × Store p M)) :
    letI := p.params
    Cut.predicted B d n (tailPost p e ρ) ≤ Cut.predicted B d n ρ := by
  let _ := p.params
  let _ : ∀ i, Fintype ((LocalSig.instruments.next (tailOp e) i).carrier × Cut.Reg X Z Co M) :=
    fun _ ↦ inferInstanceAs (Fintype ((QReg.of (U × E)).carrier × Store p M))
  exact (le_tsum (fun i ↦ Cut.predicted (A := LocalSig.instruments.next (tailOp e) i)
    B d n
    (((LocalSig.Interp.instruments (tailOp e)).frame (Cut.Reg X Z Co M)).post ρ i)) ()).trans
    (Cut.predicted_frame _ d n ρ (tailOp e))

theorem predicted_tailPost_le (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) (n : ℕ) (ρ : SubState (A × Store p M)) :
    letI := p.params
    Cut.predicted (bad (M := M) π p P T y f t j) d n (tailPost p e ρ) ≤
      Cut.predicted (bad (M := M) π p P T y f t j) d n ρ :=
  predicted_tailPost_leB e _ d n ρ

/-- **The reserve passes the final relabelling**: a reserve bound for `F r` at every post-state in
`State` and graded gives the bound for `tailF … F r` at `ρ`. -/
theorem tail_reserveB {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) (r : Resp) {bs : List (@Batch p.params)} {L : List Trial.Call}
    {n : ℕ} (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (QReg.of (U × E) × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
        Cut.reserve (Cut.predicted B d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.tailF p T y f m₀ e F r ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted B d s ρ) (c * wt ρ) (wt ρ) k ε) := by
  let _ := p.params
  rw [tailF_eq T y f m₀ e hF r ρ]
  exact (hG _ (state_tailPost e hS) (graded_tailPost e hg)).trans
    (Cut.reserve_mono (predicted_tailPost_leB e B d s ρ)
      (mul_le_mul' le_rfl (wt_tailPost_le e ρ)) (wt_tailPost_le e ρ) le_rfl le_rfl)

/-- **The reserve passes the final relabelling**: a reserve bound for `F r` at every post-state in
`State` and graded gives the bound for `tailF … F r` at `ρ`. -/
theorem tail_reserve {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) (r : Resp) {bs : List (@Batch p.params)} {L : List Trial.Call}
    {n : ℕ} (j : @Journal p.params) (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (c k ε : ℝ≥0∞)
    (hG : ∀ σ : SubState (QReg.of (U × E) × Store p M), State π p P T y f t bs L σ →
      Trial.Graded π p (material p P T) y f n σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
        Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s σ) (c * wt σ) (wt σ) k ε))
    {ρ : SubState (A × Store p M)} (hS : State π p P T y f t bs L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.tailF p T y f m₀ e F r ρ ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) d s ρ) (c * wt ρ) (wt ρ) k ε) :=
  tail_reserveB m₀ e hF r _ d s c k ε hG hS hg

end tail

end leanSphincs.QuantumGame.Qrpm.Book

end
