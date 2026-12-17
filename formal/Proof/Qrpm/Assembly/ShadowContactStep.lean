module

public import Proof.Qrpm.Assembly.ShadowContactRun
public import Proof.Qrpm.Assembly.ShadowEvent
public import Proof.Quantum.Sponge.Oracle.Hardwired.Persistence
public import Proof.Quantum.Hybrid.Graded

@[expose] public section

/-!
# The no-contact projection and its growth under direct oracle access

For hidden sets `Hh ⊆ Z`, `Hk, Hk' ⊆ X` (for instance the cells of the full frozen register `F`,
`Covers F Hh Hk Hk'`), **contact** (`Contact Hh Hk Hk'`) is the set of states `(D, W, m)` of the
hardwired register in which the live databases `D` hold a cell at a hidden key that the actual
hardwired register `W` does not hold. Outside contact, the live databases are free on the hidden
rows `F \ W` (`noContact_of_not_mem_contact`, the hypothesis `Shadow.NoContact` of the shadow
event).

**Deterministic preservation off hidden rows** (basis states, every port of `runtimeR`):

* a sponge port at a query key that is not hidden (`(a, s) ∉ hidSet`) moves a non-contact basis
  state only to non-contact basis states (`contact_of_spongeHardwired_U_ne_zero`), and keeps the
  hidden-input indicator (`hid_iff_of_spongeHardwired_U_ne_zero`);
* a read of a cell that is not hidden likewise (`contact_of_hwReadKraus_ne_zero`);
* a program port only installs rows, so contact never starts (`contact_of_hwProgKraus_ne_zero`);
* a record port keeps the databases and the hardwired cells (`contact_of_recKraus_ne_zero`).

**The operator bound** (`re_trace_sum_kraus_le`): for Kraus operators moving the hidden-input
indicator only within itself and moving the contact indicator only off it, the summed contact
weight after the step is at most the contact weight before plus the hidden mass of the input.
Hence (`tsum_potential_runtimeR_step_le`) every port of `runtimeR` raises the contact weight by at
most the hidden mass `diagMass (extHidSet Hh Hk Hk' i)` of its input (`0` for program and record
ports), and along any run from the start (`eventWeight_contact_runtimeR_le`) the final contact
weight is at most the summed hidden masses of the calls,
`totalWeight (extWeight (hiddenMass Hh Hk Hk'))`. The bound is linear in the masses: no square root
and no factor of the number of calls.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.ShadowContact

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly

/-! ## Diagonal projectors -/

section proj

variable {n : Type} [Fintype n] [DecidableEq n]

theorem setProj_mul_setProj (S T : Set n) : setProj S * setProj T = setProj (S ∩ T) := by
  rw [setProj, setProj, setProj, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT]

theorem setProj_add_compl (S : Set n) : setProj S + setProj Sᶜ = 1 := by
  rw [setProj, setProj, diagonal_add, ← diagonal_one]
  congr 1
  funext a
  by_cases hS : a ∈ S <;> simp [hS]

/-- A projector-weighted Gram operator weighs at most the Gram operator. -/
theorem re_trace_gram_setProj_le (A : Matrix n n ℂ) (S : Set n) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    (Aᴴ * setProj S * A * σ).trace.re ≤ (Aᴴ * A * σ).trace.re := by
  have e : Aᴴ * A = Aᴴ * setProj S * A + (setProj Sᶜ * A)ᴴ * (setProj Sᶜ * A) := by
    calc Aᴴ * A = Aᴴ * (setProj S + setProj Sᶜ) * A := by rw [setProj_add_compl, Matrix.mul_one]
      _ = _ := by
        rw [conjTranspose_mul, conjTranspose_setProj, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (setProj Sᶜ) (setProj Sᶜ), setProj_mul_self]
  rw [e, Matrix.add_mul, Matrix.trace_add, Complex.add_re, le_add_iff_nonneg_right]
  exact (posSemidef_conjTranspose_mul_self _).trace_mul_re_nonneg hσ

/-- The Gram operators of a complete Kraus family, compressed by a projector, sum to it. -/
theorem sum_gram_mul_setProj {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) (S : Set n) :
    ∑ r, (K r * setProj S)ᴴ * (K r * setProj S) = setProj S := by
  have h : ∀ r, (K r * setProj S)ᴴ * (K r * setProj S) = setProj S * ((K r)ᴴ * K r) * setProj S :=
    fun r ↦ by
      rw [conjTranspose_mul, conjTranspose_setProj]
      simp only [Matrix.mul_assoc]
  simp only [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hK, Matrix.mul_one, setProj_mul_self]

/-- **The operator bound of one step.** Let the Kraus operators `K r` (a complete family) keep
the indicator of `H` (`hh`) and, from inputs outside `H`, move into `C` only from `C` (`hq`).
Then the summed weight of `C` after the step is at most the weight of `C` plus that of `H`
before. -/
theorem re_trace_sum_kraus_le {ι : Type} [Fintype ι] (C H : Set n) (K : ι → Matrix n n ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) (hh : ∀ r a a', K r a' a ≠ 0 → (a' ∈ H ↔ a ∈ H))
    (hq : ∀ r a a', K r a' a ≠ 0 → a ∉ H → a' ∈ C → a ∈ C) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    ∑ r, ((K r)ᴴ * setProj C * K r * σ).trace.re ≤
      (setProj C * σ).trace.re + (setProj H * σ).trace.re := by
  have split : ∀ r, (K r)ᴴ * setProj C * K r =
      (K r * setProj H)ᴴ * setProj C * (K r * setProj H) +
        (K r * setProj C)ᴴ * setProj (C ∩ Hᶜ) * (K r * setProj C) := by
    intro r
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [mul_diagonal, conjTranspose_apply, setProj, star_mul']
    by_cases hca : K r c a = 0
    · simp [hca]
    by_cases hcb : K r c b = 0
    · simp [hcb]
    have ha := hh r a c hca
    have hb := hh r b c hcb
    by_cases hc : c ∈ H
    · have ha' : a ∈ H := ha.1 hc
      have hb' : b ∈ H := hb.1 hc
      simp [hc, ha', hb']
    · have ha' : a ∉ H := fun h ↦ hc (ha.2 h)
      have hb' : b ∉ H := fun h ↦ hc (hb.2 h)
      by_cases hC : c ∈ C
      · have haC : a ∈ C := hq r a c hca ha' hC
        have hbC : b ∈ C := hq r b c hcb hb' hC
        simp [hc, ha', hb', hC, haC, hbC]
      · simp [hc, ha', hb', hC]
  calc ∑ r, ((K r)ᴴ * setProj C * K r * σ).trace.re
      = ∑ r, (((K r * setProj H)ᴴ * setProj C * (K r * setProj H) * σ).trace.re +
          ((K r * setProj C)ᴴ * setProj (C ∩ Hᶜ) * (K r * setProj C) * σ).trace.re) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [split r, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    _ ≤ ∑ r, (((K r * setProj H)ᴴ * (K r * setProj H) * σ).trace.re +
          ((K r * setProj C)ᴴ * (K r * setProj C) * σ).trace.re) :=
        Finset.sum_le_sum fun r _ ↦ add_le_add (re_trace_gram_setProj_le _ _ hσ)
          (re_trace_gram_setProj_le _ _ hσ)
    _ = (setProj H * σ).trace.re + (setProj C * σ).trace.re := by
        rw [Finset.sum_add_distrib]
        simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
        rw [sum_gram_mul_setProj K hK, sum_gram_mul_setProj K hK]
    _ = _ := add_comm _ _

end proj

/-! ## Contact -/

section contact

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}

/-- **Contact**: the live databases hold a cell at a hidden key that the actual hardwired register
does not hold. -/
def Contact (Hh : Set Z) (Hk Hk' : Set X) : Set (HwReg X Z M) :=
  {s | (∃ z ∈ Hh, s.2.1.1 z = none ∧ s.1.1 z ≠ none) ∨
    (∃ x ∈ Hk, s.2.1.2.1 x = none ∧ s.1.2.1 x ≠ none) ∨
    (∃ x ∈ Hk', s.2.1.2.2 x = none ∧ s.1.2.2 x ≠ none)}

/-- **Outside contact, the live databases are free on the hidden rows** of every register covered
by the hidden sets. -/
theorem noContact_of_not_mem_contact {Hh : Set Z} {Hk Hk' : Set X} {F : Hw X Z}
    (hF : Covers F Hh Hk Hk') {s : HwReg X Z M} (hs : s ∉ Contact Hh Hk Hk') :
    Shadow.NoContact F s.2.1 s.1 := by
  refine ⟨fun z hW hFz ↦ ?_, fun x hW hFx ↦ ?_, fun x hW hFx ↦ ?_⟩
  · by_contra hD
    exact hs (.inl ⟨z, hF.1 z hFz, hW, hD⟩)
  · by_contra hD
    exact hs (.inr (.inl ⟨x, hF.2.1 x hFx, hW, hD⟩))
  · by_contra hD
    exact hs (.inr (.inr ⟨x, hF.2.2 x hFx, hW, hD⟩))

/-- Two database triples agree off a cell. -/
def OffCell : DbCell X Z → DbReg X Z → DbReg X Z → Prop
  | .h z, D', D => (∀ z', z' ≠ z → D'.1 z' = D.1 z') ∧ D'.2 = D.2
  | .k x, D', D => D'.1 = D.1 ∧ (∀ x', x' ≠ x → D'.2.1 x' = D.2.1 x') ∧ D'.2.2 = D.2.2
  | .k' x, D', D => D'.1 = D.1 ∧ D'.2.1 = D.2.1 ∧ ∀ x', x' ≠ x → D'.2.2 x' = D.2.2 x'

/-- A cell is hidden: in its hidden set and not hardwired. -/
def Hid (Hh : Set Z) (Hk Hk' : Set X) : DbCell X Z → Hw X Z → Prop
  | .h z, W => z ∈ Hh ∧ W.1 z = none
  | .k x, W => x ∈ Hk ∧ W.2.1 x = none
  | .k' x, W => x ∈ Hk' ∧ W.2.2 x = none

/-- **Access off the hidden rows keeps no contact**: changing the live databases at a cell that is
not hidden, with the hardwired cells unchanged, cannot start contact. -/
theorem contact_of_offCell {Hh : Set Z} {Hk Hk' : Set X} {c : DbCell X Z} {D D' : DbReg X Z}
    {W : Hw X Z} {m m' : M} (hD : OffCell c D' D) (hc : ¬Hid Hh Hk Hk' c W)
    (h : (D', W, m') ∈ Contact (M := M) Hh Hk Hk') : (D, W, m) ∈ Contact (M := M) Hh Hk Hk' := by
  rcases h with ⟨z, hz, hW, hd⟩ | ⟨x, hx, hW, hd⟩ | ⟨x, hx, hW, hd⟩
  · refine .inl ⟨z, hz, hW, ?_⟩
    cases c with
    | h z₀ =>
      have hne : z ≠ z₀ := fun e ↦ hc (e ▸ ⟨hz, hW⟩)
      rwa [← hD.1 z hne]
    | k x₀ => rwa [← hD.1]
    | k' x₀ => rwa [← hD.1]
  · refine .inr (.inl ⟨x, hx, hW, ?_⟩)
    cases c with
    | h z₀ => rwa [← congrArg Prod.fst hD.2]
    | k x₀ =>
      have hne : x ≠ x₀ := fun e ↦ hc (e ▸ ⟨hx, hW⟩)
      rwa [← hD.2.1 x hne]
    | k' x₀ => rwa [← hD.2.1]
  · refine .inr (.inr ⟨x, hx, hW, ?_⟩)
    cases c with
    | h z₀ => rwa [← congrArg Prod.snd hD.2]
    | k x₀ => rwa [← hD.2.2]
    | k' x₀ =>
      have hne : x ≠ x₀ := fun e ↦ hc (e ▸ ⟨hx, hW⟩)
      rwa [← hD.2.2 x hne]

end contact

/-! ## The ports of the hardwired runtime -/

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {Hh : Set Z} {Hk Hk' : Set X}

/-- The cell a sponge query reads. -/
def spongeCell : (i : SpongePort) → spongeIn X Z i → DbCell X Z
  | .h, a => .h (a : Z × X).1
  | .k, a => .k (a : X × Z).1
  | .k', a => .k' (a : X × Z).1

theorem mem_hidSet_sponge_iff (i : SpongePort) (a : spongeIn X Z i) (s : HwReg X Z M) :
    ((a, s) ∈ hidSet (M := M) Hh Hk Hk' (.inl (.inl i))) ↔ Hid Hh Hk Hk' (spongeCell i a) s.2.1 := by
  cases i <;> exact Iff.rfl

section sponge

variable [AddCommGroup X] [AddCommGroup Z]

theorem spongeCell_eq_of_eraseCell (i : SpongePort) {a a' : spongeIn X Z i}
    (h : eraseCell i a' = eraseCell i a) : spongeCell i a' = spongeCell i a := by
  cases i with
  | h =>
    have e := congrArg (fun D : DbReg X Z ↦ D.1 (a : Z × X).1)
      (congrFun h ((fun _ ↦ some 0), (fun _ ↦ some 0), (fun _ ↦ some 0)))
    simp only [eraseCell, Function.update_self] at e
    by_cases hx : (a : Z × X).1 = (a' : Z × X).1
    · exact congrArg DbCell.h hx.symm
    · rw [Function.update_of_ne hx] at e
      cases e
  | k =>
    have e := congrArg (fun D : DbReg X Z ↦ D.2.1 (a : X × Z).1)
      (congrFun h ((fun _ ↦ some 0), (fun _ ↦ some 0), (fun _ ↦ some 0)))
    simp only [eraseCell, Function.update_self] at e
    by_cases hx : (a : X × Z).1 = (a' : X × Z).1
    · exact congrArg DbCell.k hx.symm
    · rw [Function.update_of_ne hx] at e
      cases e
  | k' =>
    have e := congrArg (fun D : DbReg X Z ↦ D.2.2 (a : X × Z).1)
      (congrFun h ((fun _ ↦ some 0), (fun _ ↦ some 0), (fun _ ↦ some 0)))
    simp only [eraseCell, Function.update_self] at e
    by_cases hx : (a : X × Z).1 = (a' : X × Z).1
    · exact congrArg DbCell.k' hx.symm
    · rw [Function.update_of_ne hx] at e
      cases e

theorem offCell_of_eraseCell (i : SpongePort) (a : spongeIn X Z i) {D D' : DbReg X Z}
    (h : eraseCell i a D' = eraseCell i a D) : OffCell (spongeCell i a) D' D := by
  cases i with
  | h =>
    simp only [eraseCell, Prod.mk.injEq] at h
    refine ⟨fun z hz ↦ ?_, Prod.ext h.2.1 h.2.2⟩
    have e := congrFun h.1 z
    rwa [Function.update_of_ne hz, Function.update_of_ne hz] at e
  | k =>
    simp only [eraseCell, Prod.mk.injEq] at h
    refine ⟨h.1, fun x hx ↦ ?_, h.2.2⟩
    have e := congrFun h.2.1 x
    rwa [Function.update_of_ne hx, Function.update_of_ne hx] at e
  | k' =>
    simp only [eraseCell, Prod.mk.injEq] at h
    refine ⟨h.1, h.2.1, fun x hx ↦ ?_⟩
    have e := congrFun h.2.2 x
    rwa [Function.update_of_ne hx, Function.update_of_ne hx] at e

/-- A sponge port keeps the hidden-input indicator. -/
theorem hid_iff_of_spongeHardwired_U_ne_zero (W₀ : Hw X Z) (m₀ : M) (i : SpongePort)
    {a a' : spongeIn X Z i} {s s' : HwReg X Z M}
    (h : (spongeHardwired X Z W₀ m₀).U i (a', s') (a, s) ≠ 0) :
    ((a', s') ∈ hidSet (M := M) Hh Hk Hk' (.inl (.inl i)) ↔
      (a, s) ∈ hidSet (M := M) Hh Hk Hk' (.inl (.inl i))) := by
  obtain ⟨hb, ha, -⟩ := eraseCell_of_spongeHardwired_U_ne_zero W₀ m₀ i a a' s s' h
  have hc := spongeCell_eq_of_eraseCell i ha
  refine (mem_hidSet_sponge_iff i a' s').trans (Iff.trans ?_ (mem_hidSet_sponge_iff i a s).symm)
  rw [hc, hb]

/-- **A sponge port off the hidden rows keeps no contact.** -/
theorem contact_of_spongeHardwired_U_ne_zero (W₀ : Hw X Z) (m₀ : M) (i : SpongePort)
    {a a' : spongeIn X Z i} {s s' : HwReg X Z M}
    (h : (spongeHardwired X Z W₀ m₀).U i (a', s') (a, s) ≠ 0)
    (hn : (a, s) ∉ hidSet (M := M) Hh Hk Hk' (.inl (.inl i)))
    (hc : s' ∈ Contact (M := M) Hh Hk Hk') : s ∈ Contact (M := M) Hh Hk Hk' := by
  obtain ⟨hb, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero W₀ m₀ i a a' s s' h
  rw [mem_hidSet_sponge_iff] at hn
  obtain ⟨D', W', m'⟩ := s'
  obtain ⟨D, W, m⟩ := s
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
  exact contact_of_offCell (offCell_of_eraseCell i a hD) hn hc

end sponge

/-- The cell a read port reads. -/
def readCell : HwRead X Z M → DbCell X Z
  | .readH z _ => .h z
  | .readK x _ => .k x
  | .readK' x _ => .k' x

theorem mem_hidSet_read_iff (c : HwRead X Z M) (a : Unit × HwReg X Z M) :
    (a ∈ hidSet (M := M) Hh Hk Hk' (.inl (.inr c))) ↔ Hid Hh Hk Hk' (readCell c) a.2.2.1 := by
  cases c <;> exact Iff.rfl

/-- A read keeps the hardwired cells and changes the live databases only at its cell. -/
theorem eq_of_hwReadKraus_ne_zero (c : HwRead X Z M) (r : c.Result) {u u' : Unit}
    {s s' : HwReg X Z M} (h : hwReadKraus c r (u', s') (u, s) ≠ 0) :
    s'.2.1 = s.2.1 ∧ OffCell (readCell c) s'.1 s.1 := by
  obtain ⟨D', W', m'⟩ := s'
  obtain ⟨D, W, m⟩ := s
  cases c with
  | readH z upd =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [readKrausH, clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      refine ⟨(Prod.mk.inj hφ).1, ?_⟩
      rw [kroneckerMap_apply] at h₂
      have h₁ := left_ne_zero_of_mul h₂
      have h₃ := right_ne_zero_of_mul h₂
      refine ⟨fun z' hz ↦ cellRead_apply_ne_zero h₁ z' hz, ?_⟩
      by_contra hne
      exact h₃ (Matrix.one_apply_ne hne)
    · exact absurd rfl h₂
  | readK x upd =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [readKrausK, clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      refine ⟨(Prod.mk.inj hφ).1, ?_⟩
      rw [kroneckerMap_apply, kroneckerMap_apply] at h₂
      have h₀ := left_ne_zero_of_mul h₂
      have h₁ := left_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      refine ⟨?_, fun x' hx ↦ cellRead_apply_ne_zero h₁ x' hx, ?_⟩
      · by_contra hne
        exact h₀ (Matrix.one_apply_ne hne)
      · by_contra hne
        exact h₃ (Matrix.one_apply_ne hne)
    · exact absurd rfl h₂
  | readK' x upd =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [readKrausK', clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      refine ⟨(Prod.mk.inj hφ).1, ?_⟩
      rw [kroneckerMap_apply, kroneckerMap_apply] at h₂
      have h₀ := left_ne_zero_of_mul h₂
      have h₁ := left_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      refine ⟨?_, ?_, fun x' hx ↦ cellRead_apply_ne_zero h₃ x' hx⟩
      · by_contra hne
        exact h₀ (Matrix.one_apply_ne hne)
      · by_contra hne
        exact h₁ (Matrix.one_apply_ne hne)
    · exact absurd rfl h₂

/-- **A read off the hidden rows keeps no contact.** -/
theorem contact_of_hwReadKraus_ne_zero (c : HwRead X Z M) (r : c.Result) {u u' : Unit}
    {s s' : HwReg X Z M} (h : hwReadKraus c r (u', s') (u, s) ≠ 0)
    (hn : (u, s) ∉ hidSet (M := M) Hh Hk Hk' (.inl (.inr c)))
    (hc : s' ∈ Contact (M := M) Hh Hk Hk') : s ∈ Contact (M := M) Hh Hk Hk' := by
  obtain ⟨hW, hD⟩ := eq_of_hwReadKraus_ne_zero c r h
  rw [mem_hidSet_read_iff] at hn
  obtain ⟨D', W', m'⟩ := s'
  obtain ⟨D, W, m⟩ := s
  obtain rfl : W' = W := hW
  exact contact_of_offCell hD hn hc

/-- **A program port never starts contact**: it installs a row and empties the live cell there. -/
theorem contact_of_hwProgKraus_ne_zero (c : HwProg X Z) (r : c.Result) {u u' : Unit}
    {s s' : HwReg X Z M} (h : hwProgKraus (M := M) c r (u', s') (u, s) ≠ 0)
    (hc : s' ∈ Contact (M := M) Hh Hk Hk') : s ∈ Contact (M := M) Hh Hk Hk' := by
  obtain ⟨D', W', m'⟩ := s'
  obtain ⟨D, W, m⟩ := s
  cases c with
  | programH z v =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [programKrausH, clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      rw [kroneckerMap_apply] at h₂
      have h₁ := left_ne_zero_of_mul h₂
      have h₃ := right_ne_zero_of_mul h₂
      have hD2 : D'.2 = D.2 := by
        by_contra hne
        exact h₃ (Matrix.one_apply_ne hne)
      have hW : W' = ((Function.update W.1 z (some v), W.2.1, W.2.2) : Hw X Z) :=
        congrArg Prod.fst hφ
      subst hW
      rcases hc with ⟨z', hz, hW', hd⟩ | ⟨x, hx, hW', hd⟩ | ⟨x, hx, hW', hd⟩
      · have hne : z' ≠ z := by
          rintro rfl
          simp at hW'
        refine .inl ⟨z', hz, ?_, ?_⟩
        · simpa [Function.update_of_ne hne] using hW'
        · rwa [← cellDiscard_apply_ne_zero h₁ z' hne]
      · exact .inr (.inl ⟨x, hx, hW', by rwa [← congrArg Prod.fst hD2]⟩)
      · exact .inr (.inr ⟨x, hx, hW', by rwa [← congrArg Prod.snd hD2]⟩)
    · exact absurd rfl h₂
  | programK x v =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [programKrausK, clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      rw [kroneckerMap_apply, kroneckerMap_apply] at h₂
      have h₀ := left_ne_zero_of_mul h₂
      have h₁ := left_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have hD1 : D'.1 = D.1 := by
        by_contra hne
        exact h₀ (Matrix.one_apply_ne hne)
      have hD3 : D'.2.2 = D.2.2 := by
        by_contra hne
        exact h₃ (Matrix.one_apply_ne hne)
      have hW : W' = ((W.1, Function.update W.2.1 x (some v), W.2.2) : Hw X Z) :=
        congrArg Prod.fst hφ
      subst hW
      rcases hc with ⟨z, hz, hW', hd⟩ | ⟨x', hx, hW', hd⟩ | ⟨x', hx, hW', hd⟩
      · exact .inl ⟨z, hz, hW', by rwa [← hD1]⟩
      · have hne : x' ≠ x := by
          rintro rfl
          simp at hW'
        refine .inr (.inl ⟨x', hx, ?_, ?_⟩)
        · simpa [Function.update_of_ne hne] using hW'
        · rwa [← cellDiscard_apply_ne_zero h₁ x' hne]
      · exact .inr (.inr ⟨x', hx, hW', by rwa [← hD3]⟩)
    · exact absurd rfl h₂
  | programK' x v =>
    have h₂ := (one_kronecker_ne_zero h).2
    simp only [programKrausK', clsKraus_apply] at h₂
    split_ifs at h₂ with hp
    · obtain ⟨-, hφ⟩ := hp
      rw [kroneckerMap_apply, kroneckerMap_apply] at h₂
      have h₀ := left_ne_zero_of_mul h₂
      have h₁ := left_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have h₃ := right_ne_zero_of_mul (right_ne_zero_of_mul h₂)
      have hD1 : D'.1 = D.1 := by
        by_contra hne
        exact h₀ (Matrix.one_apply_ne hne)
      have hD2 : D'.2.1 = D.2.1 := by
        by_contra hne
        exact h₁ (Matrix.one_apply_ne hne)
      have hW : W' = ((W.1, W.2.1, Function.update W.2.2 x (some v)) : Hw X Z) :=
        congrArg Prod.fst hφ
      subst hW
      rcases hc with ⟨z, hz, hW', hd⟩ | ⟨x', hx, hW', hd⟩ | ⟨x', hx, hW', hd⟩
      · exact .inl ⟨z, hz, hW', by rwa [← hD1]⟩
      · exact .inr (.inl ⟨x', hx, hW', by rwa [← hD2]⟩)
      · have hne : x' ≠ x := by
          rintro rfl
          simp at hW'
        refine .inr (.inr ⟨x', hx, ?_, ?_⟩)
        · simpa [Function.update_of_ne hne] using hW'
        · rwa [← cellDiscard_apply_ne_zero h₃ x' hne]
    · exact absurd rfl h₂

end ports

/-! ## Potentials -/

section potential

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

theorem one_kronecker_hwProjector_eq_setProj {N : Type} [Fintype N] [DecidableEq N]
    (C : Set (HwReg X Z M)) [DecidablePred (· ∈ C)] :
    (1 : Matrix N N ℂ) ⊗ₖ hwProjector C = setProj {a : N × HwReg X Z M | a.2 ∈ C} := by
  rw [hwProjector, one_kronecker_labelProjector, labelProjector, setProj]
  congr 1
  funext a
  by_cases h : a.2 ∈ C <;> simp [h]

/-- The contact potential is the weight of the projector on the contact states. -/
theorem potential_hwProjector_eq {N : Type} [Fintype N] [DecidableEq N]
    (C : Set (HwReg X Z M)) [DecidablePred (· ∈ C)] (τ : Matrix (N × HwReg X Z M) (N × HwReg X Z M) ℂ) :
    potential (hwProjector C) τ =
      ENNReal.ofReal (setProj {a : N × HwReg X Z M | a.2 ∈ C} * τ).trace.re := by
  rw [potential, MatrixMap.amplifyLeft_conj, one_kronecker_hwProjector_eq_setProj,
    MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self]

theorem trace_mul_conj {n : Type} [Fintype n] [DecidableEq n] (P K σ : Matrix n n ℂ) :
    (P * MatrixMap.conj K σ).trace = (Kᴴ * P * K * σ).trace := by
  rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem re_trace_gram_setProj_nonneg {n : Type} [Fintype n] [DecidableEq n] (S : Set n)
    (K σ : Matrix n n ℂ) (hσ : σ.PosSemidef) : 0 ≤ (Kᴴ * setProj S * K * σ).trace.re := by
  have e : Kᴴ * setProj S * K = (setProj S * K)ᴴ * (setProj S * K) := by
    rw [conjTranspose_mul, conjTranspose_setProj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (setProj S) (setProj S), setProj_mul_self]
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).trace_mul_re_nonneg hσ

/-- **The step bound in potentials.** A complete Kraus family on `N × HwReg` keeping the hidden
set `Hs` and moving into contact from outside `Hs` only from contact raises the contact potential
by at most the mass of `Hs`. -/
theorem tsum_potential_kraus_le {N : Type} [Fintype N] [DecidableEq N] {ι : Type} [Fintype ι]
    (C : Set (HwReg X Z M)) [DecidablePred (· ∈ C)] (Hs : Set (N × HwReg X Z M))
    (K : ι → Matrix (N × HwReg X Z M) (N × HwReg X Z M) ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1)
    (hh : ∀ r a a', K r a' a ≠ 0 → (a' ∈ Hs ↔ a ∈ Hs))
    (hq : ∀ r a a', K r a' a ≠ 0 → a ∉ Hs → a'.2 ∈ C → a.2 ∈ C)
    {σ : Matrix (N × HwReg X Z M) (N × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (hwProjector C) (MatrixMap.conj (K r) σ) ≤
      potential (hwProjector C) σ + diagMass Hs σ := by
  simp only [potential_hwProjector_eq, trace_mul_conj]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
      re_trace_gram_setProj_nonneg _ (K r) σ hσ,
    ← ofReal_trace_setProj_mul Hs hσ]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have h := re_trace_sum_kraus_le (n := N × HwReg X Z M) {a | a.2 ∈ C} Hs K hK hh hq hσ
  exact h

/-- `tsum_potential_kraus_le` for the branches of a step given by the Kraus family. -/
theorem tsum_potential_branch_le {N : Type} [Fintype N] [DecidableEq N] {ι : Type} [Fintype ι]
    (C : Set (HwReg X Z M)) [DecidablePred (· ∈ C)] (Hs : Set (N × HwReg X Z M))
    (B : ι → MatrixMap (N × HwReg X Z M) (N × HwReg X Z M))
    (K : ι → Matrix (N × HwReg X Z M) (N × HwReg X Z M) ℂ) (hB : ∀ r, B r = MatrixMap.conj (K r))
    (hK : ∑ r, (K r)ᴴ * K r = 1) (hh : ∀ r a a', K r a' a ≠ 0 → (a' ∈ Hs ↔ a ∈ Hs))
    (hq : ∀ r a a', K r a' a ≠ 0 → a ∉ Hs → a'.2 ∈ C → a.2 ∈ C)
    {σ : Matrix (N × HwReg X Z M) (N × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (hwProjector C) (B r σ) ≤ potential (hwProjector C) σ + diagMass Hs σ := by
  simp only [hB]
  exact tsum_potential_kraus_le C Hs K hK hh hq hσ

end potential

/-! ## Runtime 2 with record ports -/

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (Hh : Set Z) (Hk Hk' : Set X)

open scoped Classical in
/-- **Every port of `runtimeR` raises the contact weight by at most the hidden mass of its
input**: a sponge or read port by the mass of the calls at a hidden cell, a program or record port
by `0`. -/
theorem tsum_potential_runtimeR_step_le (m₀ : Finset S × M) (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D)
      ((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D) ℂ) (hσ : σ.PosSemidef) :
    ∑' r, potential (hwProjector (Contact (M := Finset S × M) Hh Hk Hk'))
        (((runtimeR (X := X) (Z := Z) m₀).step i).branch r σ) ≤
      potential (hwProjector (Contact (M := Finset S × M) Hh Hk Hk')) σ +
        diagMass (extHidSet (t := recSpec S M) (M := Finset S × M) Hh Hk Hk' i) σ := by
  rcases i with ((i | c) | c) | T
  · refine tsum_potential_branch_le (N := spongeIn X Z i) (ι := Unit) _
      (hidSet (M := Finset S × M) Hh Hk Hk' (.inl (.inl i)))
      ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inl i)))).branch
      (fun _ ↦ (spongeHardwired X Z (hwEmpty X Z) m₀).U i)
      (fun r ↦ spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i r) ?_
      (fun _ a a' h ↦ hid_iff_of_spongeHardwired_U_ne_zero (hwEmpty X Z) m₀ i h)
      (fun _ a a' h hn hc ↦ contact_of_spongeHardwired_U_ne_zero (hwEmpty X Z) m₀ i h hn hc) hσ
    rw [Fintype.sum_unique]
    exact (spongeHardwired X Z (hwEmpty X Z) m₀).conjTranspose_mul_self i
  · refine tsum_potential_branch_le (N := Unit) (ι := c.Result) _
      (hidSet (M := Finset S × M) Hh Hk Hk' (.inl (.inr c)))
      ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inr c)))).branch (hwReadKraus c)
      (fun r ↦ spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r) ?_ (fun r a a' h ↦ ?_)
      (fun r a a' h hn hc ↦ contact_of_hwReadKraus_ne_zero c r h hn hc) hσ
    · cases c with
      | readH z upd => exact sum_readKrausH z upd
      | readK x upd => exact sum_readKrausK x upd
      | readK' x upd => exact sum_readKrausK' x upd
    · obtain ⟨hW, -⟩ := eq_of_hwReadKraus_ne_zero c r h
      refine (mem_hidSet_read_iff c a').trans (Iff.trans ?_ (mem_hidSet_read_iff c a).symm)
      rw [hW]
  · refine tsum_potential_branch_le (N := Unit) (ι := c.Result) _
      (hidSet (M := Finset S × M) Hh Hk Hk' (.inr c))
      ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inr c))).branch (hwProgKraus c)
      (fun r ↦ spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ c r) ?_
      (fun _ _ _ _ ↦ Iff.rfl) (fun r a a' h _ hc ↦ contact_of_hwProgKraus_ne_zero c r h hc) hσ
    cases c with
    | programH z v => exact sum_programKrausH z v
    | programK x v => exact sum_programKrausK x v
    | programK' x v => exact sum_programKrausK' x v
  · refine tsum_potential_kraus_le _ (∅ : Set (Unit × HwReg X Z (Finset S × M))) (recKraus T)
      (sum_recKraus T) (fun _ _ _ _ ↦ Iff.rfl) (fun r a a' h _ hc ↦ ?_) hσ
    rw [eq_of_recKraus_ne_zero (u := a.1) (u' := a'.1) (s := a.2) (s' := a'.2) h] at hc
    exact hc

open scoped Classical in
/-- **The contact weight of a run from the start** is at most the summed hidden masses of its
calls: `w(Contact) ≤ ∑ hiddenMass`. -/
theorem eventWeight_contact_runtimeR_le {L : LocalSig.{u, v}} (I : L.Interp)
    {Ω : QReg → Type w} {A : QReg} (m₀ : Finset S × M)
    (x : QuantumComp L (recHwSpec X Z S M) Ω A) (ρ : SubState A) :
    (runtimeR (X := X) (Z := Z) m₀).eventWeight I
        (hwProjector (Contact (M := Finset S × M) Hh Hk Hk')) x
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) ≤
      (runtimeR (X := X) (Z := Z) m₀).totalWeight I
        (fun i ↦ diagMass (extHidSet (t := recSpec S M) (M := Finset S × M) Hh Hk Hk' i)) x
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  have hρ0 : (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix).PosSemidef :=
    (ρ.prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef
  refine (eventWeight_le_potential_add_totalWeight _ I _ _
    (fun i σ hσ ↦ tsum_potential_runtimeR_step_le Hh Hk Hk' m₀ i σ hσ) x hρ0).trans
    ((add_le_add (le_of_eq ?_) le_rfl).trans (zero_add _).le)
  have hempty : (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) :
      HwReg X Z (Finset S × M)) ∉ Contact (M := Finset S × M) Hh Hk Hk' := by
    rintro (⟨z, -, -, hd⟩ | ⟨x, -, -, hd⟩ | ⟨x, -, -, hd⟩) <;> exact hd rfl
  have hz : hwProjector (Contact (M := Finset S × M) Hh Hk Hk') *
      (SubState.basis (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) :
        HwReg X Z (Finset S × M))).matrix = 0 := by
    rw [hwProjector, labelProjector, SubState.matrix_basis]
    ext a b
    rw [diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
    by_cases h : ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) = a ∧
        ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hempty]
    · simp [h]
  have hzero : potential (hwProjector (Contact (M := Finset S × M) Hh Hk Hk'))
      (ρ.matrix ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty),
        hwEmpty X Z, m₀) : HwReg X Z (Finset S × M))).matrix) = 0 := by
    rw [QuantumRuntime.potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply,
      ← mul_kronecker_mul, hz, kronecker_zero, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero]
  exact hzero

end runtimeR

end leanSphincs.QuantumGame.Qrpm.ShadowContact

end
