module

public import Proof.Qrpm.Assembly.EventHw

@[expose] public section

/-!
# Port-specific fresh bounds

`FreshBound S t ε` charges one rate `ε` to a fresh cell of each of the three databases. The parallel
QRPM transition charges the three ports separately: the local `h` port the target fraction
`u + price d`, the nonlocal `k`, `k'` ports the capacity fraction `c(T)`. This file records such
bounds and moves them along the operations the event needs.

* `PortBound S t εh εk εk'`: `FreshBound` with one rate per port; `PortBound.freshBound` collapses it
  to a common rate, `PortBound.mono` lowers the size bound and raises the rates, `portBound_of_union`
  adds the rates of two events, `PortBound.congr` moves along an equality of sets.
* `instability_h_le`, `instability_k_le`, `instability_k'_le`: with the other two databases fixed
  at most `n` entries, the instability at `n + 1` of the port's label is at most the port's rate:
  the input of `posSemidef_port_certificate` for one port.
* `PortBound.lift`: a bound on triples below `NF + t` entries transfers to the live databases below
  `t` entries read through the **left-biased** union `union F D` with any register `F` of grade at
  most `NF`. A live cell masked by `F` does not change the union: it costs nothing.
-/

open Finset
open scoped ENNReal

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge
open leanSphincs.QuantumGame.Qrpm.Event (size_or_le union_updateH union_updateH_of_hw
  union_updateK union_updateK_of_hw union_updateK' union_updateK'_of_hw card_filter_le_add
  natCast_div_le_add)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- `PortBound S t εh εk εk'`: for every triple `D ∉ S` whose three databases have fewer than `t`
entries, and every empty cell, at most the fraction `εh` (port `h`), `εk` (port `k`), `εk'`
(port `k'`) of the answers puts the filled triple in `S`. -/
structure PortBound (S : Set (Dbs X Z)) [DecidablePred (· ∈ S)] (t : ℕ) (εh εk εk' : ℝ≥0∞) :
    Prop where
  /-- Filling a cell of `D.h` with a uniform `u : X`. -/
  h : ∀ D ∉ S, D.h.size < t → D.k.size < t → D.k'.size < t → ∀ z, D.h z = none →
    ((Finset.univ.filter fun u : X ↦
        ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ S).card : ℝ≥0∞) /
      Fintype.card X ≤ εh
  /-- Filling a cell of `D.k` with a uniform `u : Z`. -/
  k : ∀ D ∉ S, D.h.size < t → D.k.size < t → D.k'.size < t → ∀ x, D.k x = none →
    ((Finset.univ.filter fun u : Z ↦
        ({ D with k := Function.update D.k x (some u) } : Dbs X Z) ∈ S).card : ℝ≥0∞) /
      Fintype.card Z ≤ εk
  /-- Filling a cell of `D.k'` with a uniform `u : Z`. -/
  k' : ∀ D ∉ S, D.h.size < t → D.k.size < t → D.k'.size < t → ∀ x, D.k' x = none →
    ((Finset.univ.filter fun u : Z ↦
        ({ D with k' := Function.update D.k' x (some u) } : Dbs X Z) ∈ S).card : ℝ≥0∞) /
      Fintype.card Z ≤ εk'

variable {S S' : Set (Dbs X Z)} [DecidablePred (· ∈ S)] {t : ℕ} {εh εk εk' : ℝ≥0∞}

/-- **One common rate**: the largest port rate is a fresh-cell rate. -/
theorem PortBound.freshBound (h : PortBound S t εh εk εk') {ε : ℝ≥0∞} (hh : εh ≤ ε)
    (hk : εk ≤ ε) (hk' : εk' ≤ ε) : FreshBound S t ε where
  h D hD h₁ h₂ h₃ z hz := (h.h D hD h₁ h₂ h₃ z hz).trans hh
  k D hD h₁ h₂ h₃ x hx := (h.k D hD h₁ h₂ h₃ x hx).trans hk
  k' D hD h₁ h₂ h₃ x hx := (h.k' D hD h₁ h₂ h₃ x hx).trans hk'

/-- A common fresh rate is a port bound with equal rates. -/
theorem FreshBound.portBound {ε : ℝ≥0∞} (h : FreshBound S t ε) : PortBound S t ε ε ε :=
  ⟨h.h, h.k, h.k'⟩

/-- Smaller size bound, larger rates. -/
theorem PortBound.mono (h : PortBound S t εh εk εk') {t' : ℕ} (ht : t' ≤ t) {δh δk δk' : ℝ≥0∞}
    (hh : εh ≤ δh) (hk : εk ≤ δk) (hk' : εk' ≤ δk') : PortBound S t' δh δk δk' where
  h D hD h₁ h₂ h₃ z hz :=
    (h.h D hD (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht) z hz).trans hh
  k D hD h₁ h₂ h₃ x hx :=
    (h.k D hD (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht) x hx).trans hk
  k' D hD h₁ h₂ h₃ x hx :=
    (h.k' D hD (h₁.trans_le ht) (h₂.trans_le ht) (h₃.trans_le ht) x hx).trans hk'

/-- A port bound moves along an equality of sets, whatever the decision instances. -/
theorem PortBound.congr {A B : Set (Dbs X Z)} {_ : DecidablePred (· ∈ A)}
    {_ : DecidablePred (· ∈ B)} (e : B = A) (h : PortBound A t εh εk εk') :
    PortBound B t εh εk εk' := by
  subst e
  convert h

/-- **The port bound of a union**: the rates add port by port. -/
theorem portBound_of_union {T U : Set (Dbs X Z)} [DecidablePred (· ∈ T)] [DecidablePred (· ∈ U)]
    (hU : ∀ D, D ∈ U ↔ D ∈ S ∨ D ∈ T) {δh δk δk' : ℝ≥0∞} (hS : PortBound S t εh εk εk')
    (hT : PortBound T t δh δk δk') : PortBound U t (εh + δh) (εk + δk) (εk' + δk') where
  h D hD h₁ h₂ h₃ z hz :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.h D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ z hz)
        (hT.h D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ z hz))
  k D hD h₁ h₂ h₃ x hx :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.k D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ x hx)
        (hT.k D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ x hx))
  k' D hD h₁ h₂ h₃ x hx :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.k' D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ x hx)
        (hT.k' D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ x hx))

/-! ## One port at a time: the instability of its label -/

section Instability

open OracleSpec

/-- **Port `h`**: with `D.k`, `D.k'` fixed at most `n` entries, the label of `S` on `D.h` has
instability at `n + 1` at most `εh`. -/
theorem instability_h_le [UniformAnswerMeasure (Z →ₒ X)] (hup : UpClosed S) {n : ℕ}
    (hε : PortBound S (n + 1) εh εk εk') (dk dk' : Database X Z) (hk : dk.size ≤ n)
    (hk' : dk'.size ≤ n) :
    Database.instability (fun dh : Database Z X ↦ decide ((⟨dh, dk, dk'⟩ : Dbs X Z) ∈ S))
      (n + 1) ≤ εh :=
  instability_le_of_fresh _ _ _
    (fun d hd z u hz ↦ by
      simp only [decide_eq_true_eq] at hd ⊢
      exact hup.h _ hd z u hz)
    fun d hd hs z hz ↦ by
      simp only [decide_eq_true_eq]
      exact hε.h ⟨d, dk, dk'⟩ (fun h ↦ by simp [h] at hd) hs (Nat.lt_succ_of_le hk)
        (Nat.lt_succ_of_le hk') z hz

/-- **Port `k`**: with `D.h`, `D.k'` fixed at most `n` entries, the label of `S` on `D.k` has
instability at `n + 1` at most `εk`. -/
theorem instability_k_le [UniformAnswerMeasure (X →ₒ Z)] (hup : UpClosed S) {n : ℕ}
    (hε : PortBound S (n + 1) εh εk εk') (dh : Database Z X) (dk' : Database X Z)
    (hh : dh.size ≤ n) (hk' : dk'.size ≤ n) :
    Database.instability (fun dk : Database X Z ↦ decide ((⟨dh, dk, dk'⟩ : Dbs X Z) ∈ S))
      (n + 1) ≤ εk :=
  instability_le_of_fresh _ _ _
    (fun d hd x u hx ↦ by
      simp only [decide_eq_true_eq] at hd ⊢
      exact hup.k _ hd x u hx)
    fun d hd hs x hx ↦ by
      simp only [decide_eq_true_eq]
      exact hε.k ⟨dh, d, dk'⟩ (fun h ↦ by simp [h] at hd) (Nat.lt_succ_of_le hh) hs
        (Nat.lt_succ_of_le hk') x hx

/-- **Port `k'`**: with `D.h`, `D.k` fixed at most `n` entries, the label of `S` on `D.k'` has
instability at `n + 1` at most `εk'`. -/
theorem instability_k'_le [UniformAnswerMeasure (X →ₒ Z)] (hup : UpClosed S) {n : ℕ}
    (hε : PortBound S (n + 1) εh εk εk') (dh : Database Z X) (dk : Database X Z)
    (hh : dh.size ≤ n) (hk : dk.size ≤ n) :
    Database.instability (fun dk' : Database X Z ↦ decide ((⟨dh, dk, dk'⟩ : Dbs X Z) ∈ S))
      (n + 1) ≤ εk' :=
  instability_le_of_fresh _ _ _
    (fun d hd x u hx ↦ by
      simp only [decide_eq_true_eq] at hd ⊢
      exact hup.k' _ hd x u hx)
    fun d hd hs x hx ↦ by
      simp only [decide_eq_true_eq]
      exact hε.k' ⟨dh, dk, d⟩ (fun h ↦ by simp [h] at hd) (Nat.lt_succ_of_le hh)
        (Nat.lt_succ_of_le hk) hs x hx

end Instability

/-! ## Through the left-biased union with a frozen register -/

section Union

variable [AddCommGroup X] [AddCommGroup Z]

/-- The triples whose union with `F` lies in `S`: the slice of an event read on `union F D`. -/
def throughUnion (F : Hw X Z) (S : Set (Dbs X Z)) : Set (Dbs X Z) :=
  {D | union F (D.h, D.k, D.k') ∈ S}

theorem mem_throughUnion {F : Hw X Z} {D : Dbs X Z} :
    D ∈ throughUnion F S ↔ union F (D.h, D.k, D.k') ∈ S :=
  Iff.rfl

theorem size_union_h_le (F : Hw X Z) (D : DbReg X Z) : (union F D).h.size ≤ F.1.size + D.1.size :=
  size_or_le F.1 D.1

theorem size_union_k_le (F : Hw X Z) (D : DbReg X Z) :
    (union F D).k.size ≤ F.2.1.size + D.2.1.size :=
  size_or_le F.2.1 D.2.1

theorem size_union_k'_le (F : Hw X Z) (D : DbReg X Z) :
    (union F D).k'.size ≤ F.2.2.size + D.2.2.size :=
  size_or_le F.2.2 D.2.2

variable {F : Hw X Z} {P : Dbs X Z → Prop} [DecidablePred P]

/-- **A masked or a fresh `h` cell of the union.** The filling answers of a live `h` cell are those
of the union's cell if `F` does not hold it, and none if `F` holds it and the union is outside. -/
theorem card_filter_union_updateH_le (D : DbReg X Z) {z : Z}
    (hD : ¬P (union F D)) :
    #(univ.filter fun u : X ↦ P (union F (Function.update D.1 z (some u), D.2.1, D.2.2))) ≤
      if F.1 z = none then
        #(univ.filter fun u : X ↦ P { union F D with h := Function.update (union F D).h z (some u) })
      else 0 := by
  rcases hW : F.1 z with _ | w
  · refine card_le_card fun u hu ↦ ?_
    have h2 := (mem_filter.1 hu).2
    rw [union_updateH F hW] at h2
    exact mem_filter.2 ⟨mem_univ _, h2⟩
  · rw [filter_false_of_mem fun u _ hu ↦ hD ?_]
    · simp
    rwa [union_updateH_of_hw F hW] at hu

/-- A masked or a fresh `k` cell of the union. -/
theorem card_filter_union_updateK_le (D : DbReg X Z) {x : X}
    (hD : ¬P (union F D)) :
    #(univ.filter fun u : Z ↦ P (union F (D.1, Function.update D.2.1 x (some u), D.2.2))) ≤
      if F.2.1 x = none then
        #(univ.filter fun u : Z ↦ P { union F D with k := Function.update (union F D).k x (some u) })
      else 0 := by
  rcases hW : F.2.1 x with _ | w
  · refine card_le_card fun u hu ↦ ?_
    have h2 := (mem_filter.1 hu).2
    rw [union_updateK F hW] at h2
    exact mem_filter.2 ⟨mem_univ _, h2⟩
  · rw [filter_false_of_mem fun u _ hu ↦ hD ?_]
    · simp
    rwa [union_updateK_of_hw F hW] at hu

/-- A masked or a fresh `k'` cell of the union. -/
theorem card_filter_union_updateK'_le (D : DbReg X Z) {x : X}
    (hD : ¬P (union F D)) :
    #(univ.filter fun u : Z ↦ P (union F (D.1, D.2.1, Function.update D.2.2 x (some u)))) ≤
      if F.2.2 x = none then
        #(univ.filter fun u : Z ↦
          P { union F D with k' := Function.update (union F D).k' x (some u) })
      else 0 := by
  rcases hW : F.2.2 x with _ | w
  · refine card_le_card fun u hu ↦ ?_
    have h2 := (mem_filter.1 hu).2
    rw [union_updateK' F hW] at h2
    exact mem_filter.2 ⟨mem_univ _, h2⟩
  · rw [filter_false_of_mem fun u _ hu ↦ hD ?_]
    · simp
    rwa [union_updateK'_of_hw F hW] at hu

private theorem div_le_of_ite_le {c : ℕ} {b : Prop} [Decidable b] {n : ℕ} {e ε : ℝ≥0∞}
    (hc : c ≤ if b then n else 0) (hb : b → (n : ℝ≥0∞) / e ≤ ε) : (c : ℝ≥0∞) / e ≤ ε := by
  split_ifs at hc with h
  · exact (ENNReal.div_le_div_right (Nat.cast_le.2 hc) _).trans (hb h)
  · rw [Nat.le_zero.1 hc, Nat.cast_zero, ENNReal.zero_div]
    exact bot_le

/-- **Through the union with a frozen register.** A port bound on triples below `NF + t` entries
gives the same rates to the live databases below `t` entries read through `union F D`, for every
`F` of grade at most `NF`. Cells masked by `F` cost nothing. -/
theorem PortBound.lift [DecidablePred (· ∈ throughUnion F S)] {NF : ℕ} (hF : dbGrade F ≤ NF)
    (h : PortBound S (NF + t) εh εk εk') : PortBound (throughUnion F S) t εh εk εk' := by
  classical
  have hFh : F.1.size ≤ NF := by simp only [dbGrade] at hF; omega
  have hFk : F.2.1.size ≤ NF := by simp only [dbGrade] at hF; omega
  have hFk' : F.2.2.size ≤ NF := by simp only [dbGrade] at hF; omega
  refine ⟨fun D hD hh hk hk' z hz ↦ ?_, fun D hD hh hk hk' x hx ↦ ?_,
    fun D hD hh hk hk' x hx ↦ ?_⟩
  · have hU : union F (D.h, D.k, D.k') ∉ S := hD
    have hc := card_filter_union_updateH_le (P := (· ∈ S)) (D.h, D.k, D.k') (z := z) hU
    refine div_le_of_ite_le (c := #(univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ throughUnion F S))
      ((card_le_card fun u hu ↦ by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu).trans hc)
      fun hW ↦ ?_
    refine h.h _ hU ((size_or_le F.1 D.h).trans_lt (by omega))
      ((size_or_le F.2.1 D.k).trans_lt (by omega)) ((size_or_le F.2.2 D.k').trans_lt (by omega))
      z ?_
    change (F.1 z).or (D.h z) = none
    rw [hW, hz]
    rfl
  · have hU : union F (D.h, D.k, D.k') ∉ S := hD
    have hc := card_filter_union_updateK_le (P := (· ∈ S)) (D.h, D.k, D.k') (x := x) hU
    refine div_le_of_ite_le (c := #(univ.filter fun u : Z ↦
      ({ D with k := Function.update D.k x (some u) } : Dbs X Z) ∈ throughUnion F S))
      ((card_le_card fun u hu ↦ by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu).trans hc)
      fun hW ↦ ?_
    refine h.k _ hU ((size_or_le F.1 D.h).trans_lt (by omega))
      ((size_or_le F.2.1 D.k).trans_lt (by omega)) ((size_or_le F.2.2 D.k').trans_lt (by omega))
      x ?_
    change (F.2.1 x).or (D.k x) = none
    rw [hW, hx]
    rfl
  · have hU : union F (D.h, D.k, D.k') ∉ S := hD
    have hc := card_filter_union_updateK'_le (P := (· ∈ S)) (D.h, D.k, D.k') (x := x) hU
    refine div_le_of_ite_le (c := #(univ.filter fun u : Z ↦
      ({ D with k' := Function.update D.k' x (some u) } : Dbs X Z) ∈ throughUnion F S))
      ((card_le_card fun u hu ↦ by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu).trans hc)
      fun hW ↦ ?_
    refine h.k' _ hU ((size_or_le F.1 D.h).trans_lt (by omega))
      ((size_or_le F.2.1 D.k).trans_lt (by omega)) ((size_or_le F.2.2 D.k').trans_lt (by omega))
      x ?_
    change (F.2.2 x).or (D.k' x) = none
    rw [hW, hx]
    rfl

end Union

end Quantum.Sponge.Short

end
