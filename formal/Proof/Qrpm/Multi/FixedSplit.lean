module

public import Proof.Qrpm.Multi.TrialHits
public import Proof.Quantum.Multi.Award
public import Proof.Qrpm.Assembly.FixedSplitBoundClear

@[expose] public section

/-!
# Clean windows for all users: the global `1024 N` exception count

The keyed pruned game (`Keyed.pruned`) makes one clear projection per **first** request of a key
`(i, m)`, averaged over its private word. If two clear families agree off a set of bad words
`Bad κ`, the game with the first exceeds the one with the second by at most the bad-word mass of
the keys not yet requested, times the weight (`prunedK_le_off`): a bad projection keeps at most
the full weight, a key is requested for the first time at most once, a repeated request charges
nothing again (`keyBad`, `keyBad_eq_rest`).

**Exceptions.** The bad words of key `(i, m)` are those whose window meets a digest label of user
`i` and message `m` with its frozen `h` cell in the registry capacities `S` (`KeyBad`). A label is
in the window of at most `L` bases (`avg_keyBad_le`: mass `keyHits κ · L / 2^160`), and the counts
of the keys not yet requested sum to Load's remaining allowance `trialHits t`
(`keyBad_le_trialHits`). There is no fixed bound of eight trial intersections: on the global load
`G = 1024` the allowance is at most `1024 #S` (`keyBad_le_load`), so for the caps of all users'
trials (`#S ≤ n · 2^50`) the total surcharge is at most `G N L u ≤ n · 2^-80` (`keyBad_le_users`,
`prunedK_clear_le`), debited once over the whole keyed trace.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm Private StaticWave
open StaticWave.Cut (retain Payoff)

/-! ## Changing the clear sets on bad words of the keyed game -/

section generic

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Stopped (wires)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Stopped.Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G G' : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))
  (Bad : Keyed.Key n → Set Word)

/-- **The bad-word mass of the keys not yet requested.** -/
noncomputable def keyBad (t : Keyed.Memo (Keyed.Key n)) : ℝ≥0∞ :=
  ∑' κ, (t κ).elim (avg fun w : Word ↦ flag (w ∈ Bad κ)) fun _ ↦ 0

/-- The bad-word mass of the keys other than `κ` not yet requested. -/
noncomputable def keyRest (t : Keyed.Memo (Keyed.Key n)) (κ : Keyed.Key n) : ℝ≥0∞ :=
  ∑' κ', if κ' = κ then 0 else (t κ').elim (avg fun w : Word ↦ flag (w ∈ Bad κ')) fun _ ↦ 0

theorem keyBad_update (t : Keyed.Memo (Keyed.Key n)) (κ : Keyed.Key n) (w : Word) :
    keyBad Bad (Function.update t κ (some w)) = keyRest Bad t κ := by
  refine tsum_congr fun κ' ↦ ?_
  by_cases h : κ' = κ
  · subst h
    simp
  · simp [h]

theorem keyBad_eq_rest {t : Keyed.Memo (Keyed.Key n)} {κ : Keyed.Key n} (ht : t κ = none) :
    keyBad Bad t = avg (fun w : Word ↦ flag (w ∈ Bad κ)) + keyRest Bad t κ := by
  unfold keyBad keyRest
  rw [← tsum_ite_eq κ (fun _ ↦ avg fun w : Word ↦ flag (w ∈ Bad κ)), ← tsum_add]
  refine tsum_congr fun κ' ↦ ?_
  by_cases h : κ' = κ
  · subst h
    simp [ht]
  · simp [h]

variable (hW : MeasurableSet W)
include hW

/-- **The keyed pruned game is a payoff.** -/
theorem prunedK_payoff {A : QReg} (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Keyed.Memo (Keyed.Key n)) : Payoff (Keyed.pruned ports R v sg suffix W G x t) := by
  have h := Keyed.award_payoff ports R v sg G (Keyed.effect R suffix W)
    (fun a ↦ Payoff.outcome (R.run₂ .instruments (suffix a)) hW) x t
  convert h using 1
  funext ρ
  exact Keyed.pruned_award ports R v sg suffix W G x t ρ

variable (hGG : ∀ A κ w, w ∉ Bad κ → G A κ w = G' A κ w)
include hGG

/-- **Changing the clear sets on bad words** costs at most the bad-word mass of the keys not yet
requested, times the weight. -/
theorem prunedK_le_off {A : QReg} (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x t ρ ≤
      Keyed.pruned ports R v sg suffix W G' x t ρ + keyBad Bad t * Cut.wt ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact le_self_add
  | primBind A B o k ih =>
    exact FixedSplit.tsum_post_le ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ Keyed.pruned ports R v sg suffix W G (k b) t)
      (fun b ↦ Keyed.pruned ports R v sg suffix W G' (k b) t) _ (fun b σ ↦ ih b suffix t σ) ρ
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact FixedSplit.tsum_post_le (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t)
        (fun r ↦ Keyed.pruned ports R v sg suffix W G' (k r) t) _ (fun r σ ↦ ih r suffix t σ) ρ
    | sign u m =>
      let pay := fun (H : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D)) (w : Word)
          (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) ↦
        ∑' r, Keyed.pruned ports R v sg suffix W H (k r) t'
          ((Keyed.request R v sg u m E e w).post σ r)
      have he (H : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D)) (σ : SubState (A × R.D)) :
          Keyed.pruned ports R v sg suffix W H (QuantumComp₂.queryBind (.sign u m) E e k) t σ =
            match t (u, m) with
            | some w => pay H w t σ
            | none => avg fun w ↦
                pay H w (Function.update t (u, m) (some w)) (retain (H A (u, m) w) σ) := by
        erw [Keyed.pruned.eq_4 ports R v sg suffix W H A t σ u m E e (fun b ↦ k b.down)]
        cases t (u, m) <;> rfl
      have hpay (w : Word) (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) :
          pay G w t' σ ≤ pay G' w t' σ + keyBad Bad t' * Cut.wt σ :=
        FixedSplit.tsum_post_le (Keyed.request R v sg u m E e w)
          (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t')
          (fun r ↦ Keyed.pruned ports R v sg suffix W G' (k r) t') _
          (fun r σ' ↦ ih r suffix t' σ') σ
      rw [he G, he G']
      cases ht : t (u, m) with
      | some w => exact hpay w t ρ
      | none =>
        dsimp only
        have hw (w : Word) :
            pay G w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) ρ) ≤
              pay G' w (Function.update t (u, m) (some w)) (retain (G' A (u, m) w) ρ) +
                (Cut.wt ρ * keyRest Bad t (u, m) + Cut.wt ρ * flag (w ∈ Bad (u, m))) := by
          by_cases hb : w ∈ Bad (u, m)
          · have hle : pay G w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) ρ) ≤
                Cut.wt ρ :=
              ((Payoff.instrument (Keyed.request R v sg u m E e w) _ fun r ↦
                prunedK_payoff ports R v sg suffix W G hW (k r)
                  (Function.update t (u, m) (some w))).le _).trans (Cut.retain_le _ ρ)
            rw [flag_true hb, mul_one]
            exact hle.trans (le_add_left le_add_self)
          · rw [hGG A (u, m) w hb, flag_false hb, mul_zero, add_zero]
            refine (hpay w _ _).trans (add_le_add le_rfl ?_)
            rw [keyBad_update, mul_comm]
            exact mul_le_mul' (Cut.retain_le _ ρ) le_rfl
        refine (avg_mono hw).trans_eq ?_
        rw [avg_add, avg_add, avg_const, avg_mul, keyBad_eq_rest Bad ht]
        ring

end generic

/-! ## Window incidence of the digest labels of all users -/

section window

open Stopped Spec QuantumBridge _root_.Quantum _root_.Quantum.Sponge

variable {n : ℕ} (P root : Fin n → Spec.Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
  (S : Finset Z) (L : ℕ)

/-- **The bad words of a key**: the window of `(i, m)` at the base of the word meets a digest
label of user `i` with its frozen `h` cell in the registry capacities `S`. -/
def KeyBad (κ : Keyed.Key n) : Set Word :=
  {w | ∃ d ∈ window (Prod.mk κ.2) (base w) L, Load.capCell k k' π (gIn P root (κ.1, d)) ∈ S}

/-- **One key**: its bad words have mass at most `keyHits κ · L / 2^160`. -/
theorem avg_keyBad_le (κ : Keyed.Key n) :
    avg (fun w : Word ↦ flag (w ∈ KeyBad P root k k' π S L κ)) ≤
      keyHits P root k k' π S κ * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  obtain ⟨i, m⟩ := κ
  let E : Finset Load.Lab :=
    univ.filter fun d : Load.Lab ↦ d.1 = m ∧ Load.capCell k k' π (gIn P root (i, d)) ∈ S
  have hb (d : Load.Lab) :
      avg (fun w : Word ↦ flag (base w ∈ Mass.windowBases d.2 L)) ≤ L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    rw [avg_equiv base (fun b ↦ flag (b ∈ Mass.windowBases d.2 L)), FixedSplit.avg_flag_mem,
      show Fintype.card Base = 2 ^ 160 from Fintype.card_bitVec 160, mul_comm, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_le_mul' (by exact_mod_cast Mass.card_windowBases_le d.2 L) le_rfl
  have hk : (keyHits P root k k' π S (i, m) : ℝ≥0∞) = #E := by
    rw [keyHits_eq]
    rfl
  rw [hk]
  calc _ ≤ avg (fun w : Word ↦ ∑ d ∈ E, flag (base w ∈ Mass.windowBases d.2 L)) := by
        refine avg_mono fun w ↦ (flag_mono fun h ↦ ?_).trans (FixedSplit.flag_exists_finset_le E _)
        obtain ⟨d, hd, hS⟩ : ∃ d ∈ window (Prod.mk m) (base w) L,
            Load.capCell k k' π (gIn P root (i, d)) ∈ S := h
        obtain ⟨h1, h2⟩ := FixedSplit.mem_window_lab hd
        refine ⟨d, ?_, h2⟩
        simp only [E, mem_filter, mem_univ, true_and]
        exact ⟨h1, hS⟩
    _ = ∑ d ∈ E, avg (fun w : Word ↦ flag (base w ∈ Mass.windowBases d.2 L)) :=
        FixedSplit.avg_finset_sum E _
    _ ≤ ∑ _d ∈ E, (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := Finset.sum_le_sum fun d _ ↦ hb d
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The counts of the keys not yet requested sum to the remaining allowance. -/
theorem sum_keyHits_eq (t : Keyed.Memo (Keyed.Key n)) :
    (∑ κ : Keyed.Key n, if t κ = none then keyHits P root k k' π S κ else 0) =
      trialHits P root k k' π S t := by
  unfold trialHits
  rw [card_eq_sum_card_fiberwise (f := gkey) (t := univ) fun _ _ ↦ mem_univ _]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [filter_filter]
  by_cases ht : t κ = none
  · simp only [ht, ↓reduceIte]
    unfold keyHits
    congr 1
    refine filter_congr fun d _ ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 ▸ ht, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  · simp only [ht, ↓reduceIte]
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun d _ h ↦ ?_)).symm
    exact ht (h.2 ▸ h.1.1)

/-- **The bad-word mass of the keys not yet requested is at most the remaining allowance** times
`L / 2^160`. -/
theorem keyBad_le_trialHits (t : Keyed.Memo (Keyed.Key n)) :
    keyBad (KeyBad P root k k' π S L) t ≤
      trialHits P root k k' π S t * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  unfold keyBad
  rw [tsum_fintype]
  calc _ ≤ ∑ κ : Keyed.Key n, (if t κ = none then (keyHits P root k k' π S κ : ℝ≥0∞) else 0) *
        (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
        refine Finset.sum_le_sum fun κ _ ↦ ?_
        cases ht : t κ with
        | none => simpa using avg_keyBad_le P root k k' π S L κ
        | some w => simp
    _ = _ := by
        rw [← Finset.sum_mul, ← sum_keyHits_eq P root k k' π S t]
        push_cast
        rfl

variable {P root k k' π}

/-- **On the global digest load**: at most `1024 #S · L / 2^160`, at every memo. -/
theorem keyBad_le_load (hs : DigestLoad1024 P root k k' π) (t : Keyed.Memo (Keyed.Key n)) :
    keyBad (KeyBad P root k k' π S L) t ≤ 1024 * #S * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  refine (keyBad_le_trialHits P root k k' π S L t).trans (mul_le_mul' ?_ le_rfl)
  exact_mod_cast trialHits_le S hs t

/-- **For the caps of all users' trials**: `1024 N L u ≤ n · 2^-80`. -/
theorem keyBad_le_users (hs : DigestLoad1024 P root k k' π) (hS : #S ≤ n * 2 ^ 50)
    (hL : L ≤ 2 ^ 20) (t : Keyed.Memo (Keyed.Key n)) :
    keyBad (KeyBad P root k k' π S L) t ≤ n * ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  refine (keyBad_le_load S L hs t).trans (le_of_eq_of_le ?_ (surcharge_le hS hL))
  rw [div_eq_mul_inv]

/-- **At the ledger count**: for at most `N'` registry capacities, `1024 N' L / 2^160`. -/
theorem keyBad_le_count {N' : ℕ} (hs : DigestLoad1024 P root k k' π) (hS : #S ≤ N')
    (t : Keyed.Memo (Keyed.Key n)) :
    keyBad (KeyBad P root k k' π S L) t ≤ 1024 * N' * L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  calc keyBad (KeyBad P root k k' π S L) t ≤ 1024 * #S * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        keyBad_le_load S L hs t
    _ ≤ 1024 * N' * (L * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

end window

/-! ## The surcharge in the keyed game -/

section clear

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid QuantumBridge
open Stopped (wires)

variable {X' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z']
  {S' : Type} {D : S' → Type} {M : Type} {B C : QReg} {α β : Type}
  {good : LazyProg X' Z' S' D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X' Z' S' M)) (v : (s : S') → D s)
  (sg : Word → Fin n → Stopped.Answer (tmplSpec X' Z' S' D M good))
  (suffix : α → QComp (recHwSpec X' Z' S' M) B C β)
  [MeasurableSpace β] (W : Set β) (G G' : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))

/-- **Clean windows only, for all users, from the global load `1024`.** If the clear families
agree off the bad words of the trial caps `S` of all users, replacing one by the other costs at
most `1024 #S · L / 2^160 ≤ n · 2^-80` times the weight, over the whole run. -/
theorem prunedK_clear_le {P root : Fin n → Spec.Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    (S : Finset Z) (L : ℕ) (hW : MeasurableSet W)
    (hGG : ∀ A κ w, w ∉ KeyBad P root k k' π S L κ → G A κ w = G' A κ w)
    (hs : DigestLoad1024 P root k k' π) (hS : #S ≤ n * 2 ^ 50) (hL : L ≤ 2 ^ 20) {A : QReg}
    (x : QComp (taggedSpec n (wires ports X' Z')) A B α) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x (fun _ ↦ none) ρ ≤
      Keyed.pruned ports R v sg suffix W G' x (fun _ ↦ none) ρ +
        n * ((2 : ℝ≥0∞) ^ 80)⁻¹ * Cut.wt ρ :=
  (prunedK_le_off ports R v sg suffix W G G' _ hW hGG x _ ρ).trans
    (add_le_add le_rfl (mul_le_mul' (keyBad_le_users S L hs hS hL _) le_rfl))

/-- **Clean windows only, at the ledger count**: for at most `N'` trial caps the replacement costs
at most `1024 N' L / 2^160` times the weight (the `bookCost` summand `G N L u` at
`N' = trialBound n`, `L = limit p`). -/
theorem prunedK_clear_count {P root : Fin n → Spec.Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    (S : Finset Z) (L : ℕ) {N' : ℕ} (hW : MeasurableSet W)
    (hGG : ∀ A κ w, w ∉ KeyBad P root k k' π S L κ → G A κ w = G' A κ w)
    (hs : DigestLoad1024 P root k k' π) (hS : #S ≤ N') {A : QReg}
    (x : QComp (taggedSpec n (wires ports X' Z')) A B α) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x (fun _ ↦ none) ρ ≤
      Keyed.pruned ports R v sg suffix W G' x (fun _ ↦ none) ρ +
        1024 * N' * L * ((2 : ℝ≥0∞) ^ 160)⁻¹ * Cut.wt ρ :=
  (prunedK_le_off ports R v sg suffix W G G' _ hW hGG x _ ρ).trans
    (add_le_add le_rfl (mul_le_mul' (keyBad_le_count S L hs hS _) le_rfl))

end clear

end leanSphincs.QuantumGame.Multi.Qrpm
