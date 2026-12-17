module

public import Proof.Quantum.Stopped.View
public import Proof.Quantum.Expectation.Certified

@[expose] public section

/-! Expected potential of stopped searches on fresh outputs.

A stopped search discloses its kept view, if any (`disclose`). On fresh uniform cells it acts on any
potential `φ` of the disclosed multiset as a coin: with probability `miss ^ n` nothing is added,
otherwise a uniform view (`avg_kept_potential`). For a monotone potential this is at most adding one
uniform view (`avg_kept_le`), so `n` independent stopped searches, with arbitrary trial lists,
repeats of the empty list and exhaustion included, are dominated by a full stream of `n`
independent uniform views (`avg_stopped_le`). For the FORS price this is the expected price
`Expectation.streamPrice n` of `Proof.Quantum.Expectation.Stream` (`avg_stopped_price_le`), monotone
in `n`, and certified for at most `Spec.Profile.limit` searches for both keys. -/

open ENNReal leanSphincs.Base.Domination

namespace leanSphincs.QuantumGame.Stopped

open leanSphincs.Security

theorem avg_eq_freshAvg {T : Type} [Fintype T] (f : T → ℝ≥0∞) :
    avg f = freshAvg (Finset.univ : Finset T) f := by
  unfold avg freshAvg
  rw [Finset.card_univ]

/-! ### Generic stopped searches -/

section Generic

variable {D Y V : Type}

/-- The views a stopped search discloses: its kept view, if any. -/
def disclose : Option V → Multiset V
  | none => 0
  | some v => {v}

/-- The views disclosed by `n` stopped searches with trial lists `ds i` on functions `F i`. -/
def stoppedDisclosed {n : ℕ} (hit : Y → Bool) (view : Y → V) (ds : Fin n → List D)
    (F : Fin n → D → Y) : Multiset V :=
  ∑ i, disclose (kept hit view (grindR hit (F i) (ds i)))

variable [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] [Fintype V]

/-- **One stopped search as a coin**: on fresh cells, nothing is disclosed with probability
`miss ^ n`, otherwise one uniform view. -/
theorem avg_kept_potential {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    {ds : List D} (hds : ds.Nodup) (φ : Multiset V → ℝ≥0∞) (d : Multiset V) :
    avg (fun f : D → Y => φ (d + disclose (kept hit view (grindR hit f ds)))) =
      miss hit ^ ds.length * φ d + (1 - miss hit ^ ds.length) * avg fun v => φ (d + {v}) := by
  rw [avg_kept hc hds fun o => φ (d + disclose o)]
  simp only [disclose, add_zero]

variable [Nonempty V]

/-- **One stopped search is dominated by one uniform view** for a monotone potential. -/
theorem avg_kept_le {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    {ds : List D} (hds : ds.Nodup) {φ : Multiset V → ℝ≥0∞} (hφ : Monotone' φ) (d : Multiset V) :
    avg (fun f : D → Y => φ (d + disclose (kept hit view (grindR hit f ds)))) ≤
      avg fun v => φ (d + {v}) := by
  rw [avg_kept_potential hc hds φ d]
  have hle : φ d ≤ avg fun v => φ (d + {v}) := by
    calc φ d = avg fun _ : V => φ d := (avg_const _).symm
      _ ≤ _ := avg_mono fun v => hφ _ _ (Multiset.le_add_right d {v})
  have hp : miss hit ^ ds.length ≤ 1 := pow_le_one₀ zero_le (miss_le_one hit)
  calc miss hit ^ ds.length * φ d + (1 - miss hit ^ ds.length) * avg (fun v => φ (d + {v}))
      ≤ miss hit ^ ds.length * avg (fun v => φ (d + {v})) +
          (1 - miss hit ^ ds.length) * avg (fun v => φ (d + {v})) := by gcongr
    _ = avg fun v => φ (d + {v}) := by rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]

/-- **Independent stopped searches are dominated by a full uniform stream** for a monotone
potential: `n` searches on independent fresh functions disclose, in expectation, no more than `n`
independent uniform views. -/
theorem avg_stopped_le {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    {φ : Multiset V → ℝ≥0∞} (hφ : Monotone' φ) :
    ∀ (n : ℕ) (ds : Fin n → List D), (∀ i, (ds i).Nodup) → ∀ d : Multiset V,
      avg (fun F : Fin n → D → Y => φ (d + stoppedDisclosed hit view ds F)) ≤
        avg fun s : Fin n → V => φ (d + (List.ofFn s : Multiset V))
  | 0, ds, _, d => by
    simp only [stoppedDisclosed, Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero,
      Multiset.coe_nil, add_zero, avg_const, le_refl]
  | n + 1, ds, hds, d => by
    let ψ : Multiset V → ℝ≥0∞ := fun e => avg fun t : Fin n → V => φ (e + (List.ofFn t : Multiset V))
    have hψ : Monotone' ψ := fun small large hle =>
      avg_mono fun t => hφ _ _ (add_le_add_left hle _)
    calc avg (fun F : Fin (n + 1) → D → Y => φ (d + stoppedDisclosed hit view ds F))
        = avg fun f : D → Y => avg fun T : Fin n → D → Y =>
            φ ((d + disclose (kept hit view (grindR hit f (ds 0)))) +
              stoppedDisclosed hit view (fun i => ds i.succ) T) := by
          rw [← avg_equiv (Fin.consEquiv fun _ => D → Y), avg_prod]
          refine avg_congr fun f => avg_congr fun T => ?_
          simp only [stoppedDisclosed, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ, add_assoc]
      _ ≤ avg fun f : D → Y => ψ (d + disclose (kept hit view (grindR hit f (ds 0)))) :=
          avg_mono fun f => avg_stopped_le hc hφ n (fun i => ds i.succ) (fun i => hds i.succ) _
      _ ≤ avg fun v => ψ (d + {v}) := avg_kept_le hc (hds 0) hψ d
      _ = avg fun s : Fin (n + 1) → V => φ (d + (List.ofFn s : Multiset V)) := by
          rw [← avg_equiv (Fin.consEquiv fun _ => V), avg_prod]
          refine avg_congr fun v => avg_congr fun t => ?_
          simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
            ← Multiset.cons_coe, add_assoc, Multiset.singleton_add]

end Generic

/-! ### The FORS price -/

section Price

variable [Params] {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]

/-- **The expected FORS price of `n` stopped searches** with uniform accepted fibers is at most the
expected price `streamPrice n` of `n` independent uniform kept views. -/
theorem avg_stopped_price_le {hit : Y → Bool} {view : Y → ForsPrice.View} {c : ℕ}
    (hc : Fibers hit view c) {n : ℕ} (ds : Fin n → List D) (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → Y => ForsPrice.price (stoppedDisclosed hit view ds F)) ≤
      Quantum.Expectation.streamPrice n := by
  have h := avg_stopped_le hc ForsPrice.price_mono n ds hds 0
  simp only [zero_add] at h
  refine h.trans_eq ?_
  rw [avg_eq_freshAvg]
  rfl

/-- The same against any longer stream. -/
theorem avg_stopped_price_le_of_le {hit : Y → Bool} {view : Y → ForsPrice.View} {c : ℕ}
    (hc : Fibers hit view c) {n m : ℕ} (hnm : n ≤ m) (ds : Fin n → List D)
    (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → Y => ForsPrice.price (stoppedDisclosed hit view ds F)) ≤
      Quantum.Expectation.streamPrice m :=
  (avg_stopped_price_le hc ds hds).trans (Quantum.Expectation.streamPrice_mono hnm)

/-- Stopped searches on fresh outputs, accepted on landing, disclosing `outputKept`. -/
theorem avg_stopped_landed_price_le {n : ℕ} (ds : Fin n → List D) (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → HashOutput =>
        ForsPrice.price (stoppedDisclosed landedHit Quantum.Fibers.outputKept ds F)) ≤
      Quantum.Expectation.streamPrice n :=
  avg_stopped_price_le fibers_landedHit ds hds

/-- The same on fresh 1088-bit rates. -/
theorem avg_stopped_rate_price_le {n : ℕ} (ds : Fin n → List D) (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → Quantum.Fibers.Rate =>
        ForsPrice.price (stoppedDisclosed (landedHit ∘ Quantum.Fibers.rateOutput)
          (Quantum.Fibers.outputKept ∘ Quantum.Fibers.rateOutput) ds F)) ≤
      Quantum.Expectation.streamPrice n :=
  avg_stopped_price_le fibers_landedHit_rate ds hds

end Price

/-! ### Certified bounds for at most `Spec.Profile.limit` searches -/

section Automated

attribute [local instance] automatedUsersKey

/-- Automated key: at most `Spec.Profile.limit .automated` stopped searches on fresh outputs have
expected FORS price at most `1.5668 · 2^-160`. -/
theorem avg_stopped_price_automated_le {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (hn : n ≤ Spec.Profile.limit .automated) (ds : Fin n → List D) (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → HashOutput =>
        ForsPrice.price (stoppedDisclosed landedHit Quantum.Fibers.outputKept ds F)) ≤
      ENNReal.ofReal (15668 / 10000 / 2 ^ 160) :=
  (avg_stopped_landed_price_le ds hds).trans
    (Quantum.Expectation.streamPrice_automated_le_of_le hn)

end Automated

section Standard

attribute [local instance] standardUsersKey

/-- Standard key: at most `Spec.Profile.limit .standard` stopped searches on fresh outputs have
expected FORS price at most `0.4242 · 2^-160`. -/
theorem avg_stopped_price_standard_le {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (hn : n ≤ Spec.Profile.limit .standard) (ds : Fin n → List D) (hds : ∀ i, (ds i).Nodup) :
    avg (fun F : Fin n → D → HashOutput =>
        ForsPrice.price (stoppedDisclosed landedHit Quantum.Fibers.outputKept ds F)) ≤
      ENNReal.ofReal (4242 / 10000 / 2 ^ 160) :=
  (avg_stopped_landed_price_le ds hds).trans
    (Quantum.Expectation.streamPrice_standard_le_of_le hn)

end Standard

end leanSphincs.QuantumGame.Stopped

end
