module

public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Width

@[expose] public section

/-!
# Coherent choice at width `P` from one direct layer of width `2 * P`

A coherent-choice layer has `P` slots, each on a register `C` split by `e : C ≃ R false ⊕ R true`;
the summand tag of each slot is quantum and every pattern of tags may be in superposition. One such
layer is simulated by **one** direct layer of width `2 * P` at the fixed port vector `pairPorts P`:
slot `j` owns the two target lanes `pairIdx P (j, false)` and `pairIdx P (j, true)`.

The routing isometry (`pairEmbed`) sends the selected summand of slot `j` to its lane of that
port, fills its other lane with the dummy of the other port (`Choice.Dummies`), and keeps the tag
of the slot in a workspace bit. Its amplitude is a product over slots and target lanes; the columns
are orthonormal by the product-of-sums identity over the target lanes and the dummy norms
(`pairEmbed_isometry`). If every port fixes its dummy, the isometry intertwines the coherent layer
with the direct layer (`basisMatrix_mul_pairEmbed`), so the routed block is the coherent layer
exactly, on arbitrary entangled inputs (`run₂_pairBlock`). Nothing is measured: undoing the routing
is the adjoint.

Through the compiler of `Proof.Quantum.Compile.Basic` (`double`): exact fixed-world law with the
signing log (`lawOf_double`), the same depth `q` and signing count (`bounded_double`), and the
security transfer from width `2 * P` to coherent choice at width `P` (`secure_double`). Width
zero is included.
-/

open Matrix
open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {Ω : Type} {R : Bool → QReg} {C : QReg} {P : ℕ}

/-! ## The paired port vector -/

/-- Slot `j` and port `b` give the target lane `pairIdx P (j, b)`. -/
def pairIdx (P : ℕ) : Fin P × Bool ≃ Fin (2 * P) :=
  (Equiv.prodComm _ _).trans ((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- The fixed port vector of the widened layer: lane `pairIdx P (j, b)` calls port `b`. -/
def pairPorts (P : ℕ) : Fin (2 * P) → Bool :=
  fun k ↦ ((pairIdx P).symm k).2

/-- The source slot of a target lane. -/
def pairSlot (P : ℕ) : Fin (2 * P) → Fin P :=
  fun k ↦ ((pairIdx P).symm k).1

/-! ## Tags and summands of a coherent slot -/

section slot

variable (e : C ≃ R false ⊕ R true)

/-- The summand tag of a basis state of a slot. -/
def pairTag (c : C) : Bool :=
  (e c).isRight

/-- The content of a slot on the summand `R b`, if it lies there. -/
def pairSel : (b : Bool) → C → Option (R b)
  | false, c => (e c).getLeft?
  | true, c => (e c).getRight?

theorem pairTag_perm (A : Action R) (c : C) : pairTag e (Choice.perm e A c) = pairTag e c := by
  rcases h : e c with t | t <;> simp [pairTag, Choice.perm, h]

theorem pairSel_perm (A : Action R) (b : Bool) (c : C) :
    pairSel e b (Choice.perm e A c) = (pairSel e b c).map (A b) := by
  cases b <;> rcases h : e c with t | t <;> simp [pairSel, Choice.perm, h]

/-- The amplitude of target lane `t` of port `b` for a slot `c` with workspace bit `β`: the
content of the slot if `β` selects `b`, the dummy otherwise. -/
def pairAmp (d : ∀ b, R b → ℂ) (b : Bool) (t : R b) (β : Bool) (c : C) : ℂ :=
  if β = b then (if pairSel e b c = some t then 1 else 0) else d b t

/-- The inner product of two lanes of port `b`. -/
def pairGram (b β : Bool) (c c' : C) : ℂ :=
  if β = b then (if pairSel e b c = pairSel e b c' ∧ (pairSel e b c).isSome then 1 else 0) else 1

theorem sum_pairAmp (D : Choice.Dummies R) (b β : Bool) (c c' : C) :
    ∑ t : R b, star (pairAmp e D.d b t β c) * pairAmp e D.d b t β c' = pairGram e b β c c' := by
  unfold pairAmp pairGram
  by_cases hβ : β = b
  · subst hβ
    simp only [↓reduceIte]
    rcases h : pairSel e β c with _ | t₀
    · simp
    · simp only [Option.some.injEq, apply_ite star, star_one, star_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Option.isSome_some, and_true]
      exact if_congr eq_comm rfl rfl
  · simp only [hβ, ↓reduceIte]
    exact D.norm b

theorem sum_pairGram (c c' : C) :
    ∑ β : Bool, star (if β = pairTag e c then (1 : ℂ) else 0) *
        (if β = pairTag e c' then 1 else 0) * ∏ b : Bool, pairGram e b β c c' =
      if c = c' then 1 else 0 := by
  have hcc : (c = c') ↔ (e c = e c') := e.injective.eq_iff.symm
  simp only [hcc, Fintype.sum_bool, Fintype.prod_bool]
  rcases hc : e c with t | t <;> rcases hc' : e c' with t' | t' <;>
    simp [pairTag, pairSel, pairGram, hc, hc']

end slot

/-! ## The routing isometry -/

section embed

variable (e : C ≃ R false ⊕ R true) (d : ∀ b, R b → ℂ)

/-- **The routing matrix** of a coherent layer into the widened direct layer, with the tags in the
workspace. -/
def pairEmbed :
    Matrix (((k : Fin (2 * P)) → R (pairPorts P k)) × (Fin P → Bool)) (Fin P → C) ℂ :=
  Matrix.of fun x s ↦ (∏ j, if x.2 j = pairTag e (s j) then (1 : ℂ) else 0) *
    ∏ k, pairAmp e d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s (pairSlot P k))

theorem pairEmbed_apply (x : ((k : Fin (2 * P)) → R (pairPorts P k)) × (Fin P → Bool))
    (s : Fin P → C) :
    pairEmbed e d x s = (∏ j, if x.2 j = pairTag e (s j) then (1 : ℂ) else 0) *
      ∏ k, pairAmp e d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s (pairSlot P k)) :=
  rfl

/-- **The routing matrix is an isometry**, for every pattern of tags and repeated contents. -/
theorem pairEmbed_isometry (D : Choice.Dummies R) :
    (pairEmbed (P := P) e D.d)ᴴ * pairEmbed (P := P) e D.d = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, pairEmbed_apply]
  set G : Fin P → Bool → (Fin P → Bool) → ℂ := fun j b w ↦ pairGram e b (w j) (s j) (s' j)
  calc ∑ x : ((k : Fin (2 * P)) → R (pairPorts P k)) × (Fin P → Bool),
        star ((∏ j, if x.2 j = pairTag e (s j) then (1 : ℂ) else 0) *
          ∏ k, pairAmp e D.d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s (pairSlot P k))) *
        ((∏ j, if x.2 j = pairTag e (s' j) then (1 : ℂ) else 0) *
          ∏ k, pairAmp e D.d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s' (pairSlot P k)))
      = ∑ w : Fin P → Bool, (∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0)) *
          ∑ x : (k : Fin (2 * P)) → R (pairPorts P k), ∏ k,
            star (pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (s (pairSlot P k))) *
              pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (s' (pairSlot P k)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [star_mul', star_prod, Finset.prod_mul_distrib]
        ring
    _ = ∑ w : Fin P → Bool, (∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0)) *
          ∏ k, G (pairSlot P k) (pairPorts P k) w := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Fintype.prod_sum (fun k (t : R (pairPorts P k)) ↦
          star (pairAmp e D.d (pairPorts P k) t (w (pairSlot P k)) (s (pairSlot P k))) *
            pairAmp e D.d (pairPorts P k) t (w (pairSlot P k)) (s' (pairSlot P k)))]
        simp only [sum_pairAmp e D, G]
    _ = ∑ w : Fin P → Bool, ∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0) *
            ∏ b : Bool, pairGram e b (w j) (s j) (s' j) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.prod_mul_distrib (s := Finset.univ)
          (f := fun j ↦ star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
            (if w j = pairTag e (s' j) then 1 else 0))
          (g := fun j ↦ ∏ b : Bool, pairGram e b (w j) (s j) (s' j))]
        congr 1
        calc ∏ k, G (pairSlot P k) (pairPorts P k) w
            = ∏ a : Fin P × Bool, G (pairSlot P (pairIdx P a)) (pairPorts P (pairIdx P a)) w :=
              (Fintype.prod_equiv (pairIdx P) _ _ fun _ ↦ rfl).symm
          _ = ∏ a : Fin P × Bool, G a.1 a.2 w := by
              simp only [pairSlot, pairPorts, Equiv.symm_apply_apply]
          _ = ∏ j, ∏ b : Bool, G j b w := Fintype.prod_prod_type _
    _ = ∏ j, ∑ β : Bool, star (if β = pairTag e (s j) then (1 : ℂ) else 0) *
          (if β = pairTag e (s' j) then 1 else 0) * ∏ b : Bool, pairGram e b β (s j) (s' j) :=
        (Fintype.prod_sum fun j (β : Bool) ↦ star (if β = pairTag e (s j) then (1 : ℂ) else 0) *
          (if β = pairTag e (s' j) then 1 else 0) * ∏ b : Bool, pairGram e b β (s j) (s' j)).symm
    _ = ∏ j, if s j = s' j then (1 : ℂ) else 0 := by simp only [sum_pairGram]
    _ = if s = s' then 1 else 0 := by
        by_cases h : s = s'
        · subst h
          simp
        · obtain ⟨j, hj⟩ : ∃ j, s j ≠ s' j := by
            by_contra hc
            exact h (funext fun j ↦ not_not.mp fun hj ↦ hc ⟨j, hj⟩)
          simp only [h, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **Intertwining.** If every port fixes its dummy, the routing matrix intertwines the coherent
layer with the widened direct layer, the workspace being left alone. -/
theorem basisMatrix_mul_pairEmbed (D : Choice.Dummies R) {A : Action R} (hD : D.Fixed A)
    (u : Fin P → Unit) :
    basisMatrix ((act (2 * P) A (pairPorts P)).prodCongr (Equiv.refl (Fin P → Bool))) *
        pairEmbed e D.d =
      pairEmbed e D.d * basisMatrix (act P (Choice.choiceAct e A) u) := by
  ext ⟨x, w⟩ s
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply, pairEmbed_apply, pairEmbed_apply]
  have hd : ∀ b t, D.d b ((A b).symm t) = D.d b t := fun b t ↦ by
    simpa using (hD b ((A b).symm t)).symm
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (if w j = pairTag e (s j) then (1 : ℂ) else 0) =
      if w j = pairTag e (Choice.perm e A (s j)) then 1 else 0
    rw [pairTag_perm]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    change pairAmp e D.d (pairPorts P k) ((A (pairPorts P k)).symm (x k)) (w (pairSlot P k))
        (s (pairSlot P k)) =
      pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (Choice.perm e A (s (pairSlot P k)))
    unfold pairAmp
    rw [pairSel_perm, hd]
    split_ifs <;> first
      | rfl
      | (rcases h : pairSel e (pairPorts P k) (s (pairSlot P k)) with _ | t₀ <;>
          simp_all [Equiv.eq_symm_apply])

end embed

/-! ## The routed block and the compiler -/

variable (e : C ≃ R false ⊕ R true) (D : Choice.Dummies R)

/-- **One widened layer per coherent layer**: route the slots into `pairPorts P`, call once,
undo. -/
noncomputable def pairBlock (u : Fin P → Unit) : Block (reg (2 * P) R) (reg P (choiceFam C) u) :=
  Width.isoBlock (R := reg (2 * P) R) (W := QReg.of (Fin P → Bool)) (pairPorts P)
    (pairEmbed e D.d) (pairEmbed_isometry e D) (Equiv.refl _)

/-- The block makes one direct call. -/
theorem pairBlock_cost (u : Fin P → Unit) : QuantumComp.IsTotalQueryBound (pairBlock e D u) 1 :=
  Width.isoBlock_cost ..

/-- **Exact layer.** Against the widened direct layer, the block is the coherent layer, on
arbitrary entangled inputs. -/
theorem run₂_pairBlock {A : Action R} (hD : D.Fixed A) (u : Fin P → Unit) :
    (unitaryOracle (act (2 * P) A)).run₂ .instruments (pairBlock e D u) =
      (SubInstrument.relabel (act P (Choice.choiceAct e A) u)).frame Unit :=
  Width.run₂_isoBlock (R := reg (2 * P) R) (W := QReg.of (Fin P → Bool)) (act (2 * P) A)
    (pairPorts P) _ _ _ _ (basisMatrix_mul_pairEmbed e D hD u)

/-- The compiler replacing each coherent layer of width `P` by one direct layer of width
`2 * P`. -/
noncomputable def double : Compiler (reg P (choiceFam C)) (reg (2 * P) R) 1 where
  blk u := pairBlock e D u
  cost u := pairBlock_cost e D u

/-- The widened adversary. -/
noncomputable def widen (a : Adversary P (choiceFam C)) : Adversary (2 * P) R :=
  (double e D).compile a

theorem oracle_double {A : Action R} (hD : D.Fixed A) :
    (double (P := P) e D).oracle (oracle (2 * P) A) = oracle P (Choice.choiceAct e A) :=
  (double e D).oracle_unitary fun u ↦ run₂_pairBlock e D hD u

/-- **Fixed-world law**: forgery and chronological signing log. -/
theorem lawOf_widen {A : Action R} (hD : D.Fixed A) (h : Honest) (a : Adversary P (choiceFam C)) :
    lawOf (oracle (2 * P) A) h (widen e D a) = lawOf (oracle P (Choice.choiceAct e A)) h a := by
  rw [widen, Compiler.lawOf_compile, oracle_double e D hD]

theorem winOf_widen {A : Action R} (hD : D.Fixed A) (h : Honest) (a : Adversary P (choiceFam C)) :
    winOf (oracle (2 * P) A) h (widen e D a) = winOf (oracle P (Choice.choiceAct e A)) h a := by
  rw [winOf, winOf, lawOf_widen e D hD]

/-- **Bounded transfer**: the same number of layers and signing requests. -/
theorem bounded_widen {a : Adversary P (choiceFam C)} {q s : ℕ} (ha : Bounded a q s) :
    Bounded (widen e D a) q s := by
  have hb := (double e D).bounded ha
  rw [one_mul] at hb
  exact hb

theorem sampledWin_widen (μ : Distribution Ω) {A : Ω → Action R} (hD : ∀ ω, D.Fixed (A ω))
    (h : Ω → Honest) (a : Adversary P (choiceFam C)) :
    sampledWin μ (fun ω ↦ oracle (2 * P) (A ω)) h (widen e D a) =
      sampledWin μ (fun ω ↦ oracle P (Choice.choiceAct e (A ω))) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_widen e D (hD ω) (h ω) a)

/-- **Security transfer, `(2 P, q)`.** A bound for direct layers of width `2 * P` at the paired
port vector, with sampled actions fixing the dummies, holds for coherent-choice layers of width
`P` at the same depth, signing limit and bound. -/
theorem secure_widen {μ : Distribution Ω} {A : Ω → Action R} (hD : ∀ ω, D.Fixed (A ω))
    {h : Ω → Honest} {s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : Secure (2 * P) R μ (fun ω ↦ oracle (2 * P) (A ω)) h s bound) :
    Secure P (choiceFam C) μ (fun ω ↦ oracle P (Choice.choiceAct e (A ω))) h s bound :=
  QuantumGame.Secure.of_bounded fun q a ha ↦ (sampledWin_widen e D μ hD h a).symm.trans_le
    (QuantumGame.Secure.apply_bounded hs q (widen e D a) (bounded_widen e D ha))

end leanSphincs.QuantumGame.Parallel

end
