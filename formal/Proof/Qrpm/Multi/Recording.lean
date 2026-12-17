module

public import Proof.Qrpm.Multi.Bank
public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Assembly.BookFrames

@[expose] public section

/-!
# The joint record port

A disclosure of any user is the record port `Trial.rpost m₀ c` of the common store, followed by
the relabelling `Trial.join`. It moves neither the databases nor the hardwired cells, so:

* `Pages.StateJ.rpost`, `Pages.gradedJ_rpost`, `Pages.RoomJ.rpost`, `Pages.ValidJ.rpost`: the
  book state, the global grade, the room and validity are kept;
* `freshAll_join_rpost`: fresh cells stay fresh;
* `tsum_wt_join_rpost`: the branches carry at most the weight;
* `tsum_mass_join_rpost`, `tsum_expect_join_rpost`: the branches carry at most the mass of an event
  reading only the databases, also averaged over a forecast;
* `tsum_evₙ_join_rpost`, `tsum_expect_evₙ_join_rpost`: in particular for the bank event `evₙ`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  QuantumBridge _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged FullPrior GraphSigner Security
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.Trial (Supp DSupp DbFree)
open scoped Classical ENNReal

variable {D : QReg}

/-! ## Weight, fresh cells and database events -/

section mass

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {m₀ : Finset S × M}

local notation "St" => Live.State X Z S M

theorem tsum_wt_join_rpost (c : Finset S) (ρ : SubState (D × St)) :
    ∑' r, wt (Trial.join (Trial.rpost m₀ c ρ r)) ≤ wt ρ := by
  simp only [Trial.wt_join]
  exact Trial.tsum_wt_rpost m₀ c ρ

theorem freshAll_join_rpost (c : Finset S) (r : Finset S × M) (L : List X)
    {ρ : SubState (D × St)} (h : QuerySupportedOn Prod.snd (Trial.FreshAll L) ρ.matrix) :
    QuerySupportedOn Prod.snd (Trial.FreshAll (S := S) (M := M) L)
      (Trial.join (Trial.rpost m₀ c ρ r)).matrix :=
  Trial.supp_join (Trial.freshAll_rpost m₀ c r L h)

/-- The record port keeps every support reading only the hardwired cells. -/
theorem supp_join_rpost {Q : Set St} (hQ : ∀ s s' : St, s.2.1 = s'.2.1 → s ∈ Q → s' ∈ Q)
    (c : Finset S) (r : Finset S × M) {ρ : SubState (D × St)} (h : Supp Q ρ.matrix) :
    Supp Q (Trial.join (Trial.rpost m₀ c ρ r)).matrix :=
  Trial.supp_join (Trial.supp_rpost m₀ c r (fun t s _ e hs ↦ hQ s t e.symm hs) h)

/-- The record port keeps every decompressed support reading only the databases and the
hardwired cells. -/
theorem dsupp_join_rpost {G : Set St} (hG : DbFree G) (c : Finset S) (r : Finset S × M)
    {ρ : SubState (D × St)} (h : DSupp G ρ.matrix) :
    DSupp G (Trial.join (Trial.rpost m₀ c ρ r)).matrix :=
  Trial.dsupp_join (Qrom.Assembly.Trial.dsupp_record m₀ hG c r _ h)

/-- **The record port does not raise the mass of an event reading only the databases.** -/
theorem tsum_mass_join_rpost (E : Set St) (hE : ∀ s s' : St, s'.1 = s.1 → s' ∈ E → s ∈ E)
    (c : Finset S) (ρ : SubState (D × St)) :
    ∑' r, mass E (Trial.join (Trial.rpost m₀ c ρ r)) ≤ mass E ρ := by
  have e (r : Finset S × M) :
      mass E (Trial.join (Trial.rpost m₀ c ρ r)) =
        potential (hwProjector E)
          (((runtimeR (X := X) (Z := Z) m₀).step (.inr c)).branch r
            (callInput (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) c D)
              (runtimeR (X := X) (Z := Z) m₀).D ρ.matrix)) := by
    rw [mass_diag, Trial.diag_join_snd, ← mass_diag (A := QReg.of (Unit × D))]
    exact potential_queryStep (runtimeR (X := X) (Z := Z) m₀) (hwProjector E)
      (.inr c) D (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) c D) r ρ.matrix
  simp only [e]
  refine (Book.tsum_potential_rec m₀ c E (fun s s' h1 _ hs ↦ hE s s' h1 hs)
    (posSemidef_callInput (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) c D)
      ρ.posSemidef)).trans_eq ?_
  exact potential_callInput (D := (runtimeR (X := X) (Z := Z) m₀).D)
    (hwProjector E) (Trial.rsplitR (X₀ := X) (Z₀ := Z) (M := M) c D) ρ.matrix

/-- **The forecast of a database event does not rise across the record port.** -/
theorem tsum_expect_join_rpost {N : ℕ} {V : Type} [Fintype V] (Tp : Tapes N V) (R : Tp.Res)
    (d : Fin N → Multiset V) (E : (Fin N → Multiset V) → Set St)
    (hE : ∀ e (s s' : St), s'.1 = s.1 → s' ∈ E e → s ∈ E e) (c : Finset S)
    (ρ : SubState (D × St)) :
    ∑' r, Tp.expect R d (fun e ↦ mass (E e) (Trial.join (Trial.rpost m₀ c ρ r))) ≤
      Tp.expect R d (fun e ↦ mass (E e) ρ) := by
  unfold Tapes.expect
  rw [← avg_tsum]
  exact avg_mono fun _ ↦ tsum_mass_join_rpost _ (hE _) c ρ

end mass

/-! ## The bank event -/

section bank

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X} {F : Hw X Z}
  {t : SpongeKeys X Z} {m₀ : Finset (@Coord p.params n) × (Fin n → M)}

theorem bookBad7ₙ_db (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (s s' : StoreJ p n M) (h1 : s'.1 = s.1)
    (hs : s' ∈ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d) :
    s ∈ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d := by
  obtain ⟨D₀, W, m⟩ := s
  obtain ⟨D₁, W', m'⟩ := s'
  change D₁ = D₀ at h1
  subst h1
  exact (evₙ_blind j d).1 hs

/-- **The record port does not raise the bank event.** -/
theorem tsum_evₙ_join_rpost (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (c : Finset (@Coord p.params n))
    (ρ : SubState (D × QReg.of (StoreJ p n M))) :
    ∑' r, evₙ π p A T y F t j d (Trial.join (Trial.rpost m₀ c ρ r)) ≤ evₙ π p A T y F t j d ρ :=
  tsum_mass_join_rpost _ (bookBad7ₙ_db j d) c ρ

/-- **The forecast bank does not rise across the record port.** -/
theorem tsum_expect_evₙ_join_rpost (Tp : Tapes n (@ForsPrice.View p.params)) (R : Tp.Res)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (c : Finset (@Coord p.params n)) (ρ : SubState (D × QReg.of (StoreJ p n M))) :
    ∑' r, Tp.expect R d (fun e ↦ evₙ π p A T y F t j e (Trial.join (Trial.rpost m₀ c ρ r))) ≤
      Tp.expect R d (fun e ↦ evₙ π p A T y F t j e ρ) :=
  tsum_expect_join_rpost Tp R d _ (fun e ↦ bookBad7ₙ_db j e) c ρ

end bank

/-! ## The book state, grade, room and validity -/

namespace Pages

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {m₀ : Finset S × M}
  {n : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

local notation "St" => Live.State X Z S M

/-- **The record port keeps the global grade.** -/
theorem gradedJ_rpost {g : ℕ} {ρ : SubState (D × St)} (h : GradedJ π p A T y f g ρ)
    (c : Finset S) (r : Finset S × M) :
    GradedJ π p A T y f g (Trial.join (Trial.rpost m₀ c ρ r)) :=
  gradedJ_join (Prior.Growth.query (FullPrior.growth (hwHJ π p A T y f) (hwKJ p A T y)
    (hwK'J π p A T y f) m₀) (.inr c) D (Trial.rsplitR (M := M) c D) r h)

/-- **The record port keeps the book state.** -/
theorem StateJ.rpost {B : Triple.Registry X Z} {bs : Fin n → List (@Batch p.params)}
    {L : List Trial.Call} {ρ : SubState (D × St)} (h : StateJ π p A T y f t B bs L ρ)
    (c : Finset S) (r : Finset S × M) :
    StateJ π p A T y f t B bs L (Trial.join (Trial.rpost m₀ c ρ r)) where
  safe := supp_join_rpost (fun s s' e hs ↦ by
    change SafeJ π p A T y f bs s'.2.1; rw [← e]; exact hs) c r h.safe
  total := dsupp_join_rpost (fun s s' hs h1 _ ↦ by
    change NoBotDb s'.1; rw [h1]; exact hs) c r h.total
  fixed := by
    refine ⟨?_, supp_join_rpost (Q := {s : St | DeployTrial.OffW B s.2.1})
      (fun s s' e hs ↦ by change DeployTrial.OffW B s'.2.1; rw [← e]; exact hs) c r h.fixed.2⟩
    have hd : DSupp (Triple.secSet3 (Finset S × M) B t) ρ.matrix :=
      (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext h.fixed.1)
    exact congrArg SubState.matrix ((Qrom.Assembly.Trial.ecut_eq_iff _ _).mpr
      (dsupp_join_rpost (fun s s' hs h1 _ ↦ by
        change Triple.SecEvent3 _ t s'.1; rw [h1]; exact hs) c r hd))
  reads := dsupp_join_rpost (Trial.dbFree_pageD π L) c r h.reads

/-- **The record port keeps the room.** -/
theorem RoomJ.rpost {C c' s : ℕ} {L : List Trial.Call} {ρ : SubState (D × St)}
    (h : RoomJ π p A T y f C c' s L ρ) (c : Finset S) (r : Finset S × M) :
    RoomJ π p A T y f C c' s L (Trial.join (Trial.rpost m₀ c ρ r)) :=
  let ⟨hl, m, hm, hg⟩ := h
  ⟨hl, m, hm, gradedJ_rpost hg c r⟩

/-- **The record port keeps validity.** -/
theorem ValidJ.rpost {B : Triple.Registry X Z} {C c' s : ℕ} {j : Fin n → @Journal p.params}
    {l : Multi.Log n} {mo : Keyed.Memo (Keyed.Key n)} {ρ : SubState (D × St)}
    (h : ValidJ π p A T y f t B C c' j l mo s ρ) (c : Finset S) (r : Finset S × M) :
    ValidJ π p A T y f t B C c' j l mo s (Trial.join (Trial.rpost m₀ c ρ r)) :=
  let ⟨hf, L, hS, hR, hSt⟩ := h
  ⟨hf, L, hS, hR.rpost c r, hSt.rpost c r⟩

end Pages

end leanSphincs.QuantumGame.Multi.Qrpm

end
