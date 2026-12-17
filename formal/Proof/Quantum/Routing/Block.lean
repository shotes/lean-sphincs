module

public import QuantumFoundations.Oracle.Unitary
public import QuantumFoundations.SubInstrument.Relabel

@[expose] public section

/-!
# Routing one register through a query port next to a dummy

A source register `S` is split by an injective classification `f : S → T ⊕ N`: a basis state
`s` with `f s = inl t` is *active* and is routed to the query register `T`; one with
`f s = inr n` is *inactive*, its label `some n` is moved to the workspace `Option N`, and the
query register is filled with a fixed dummy vector `d`. The routing isometry is

    V |s⟩ = |t⟩ ⊗ |none⟩      if f s = inl t,
    V |s⟩ = d ⊗ |some n⟩      if f s = inr n

(`embed`, `embed_isometry`). The workspace flag makes the two kinds orthogonal, so `V` is an
isometry for every unit vector `d` and every injective `f`.

If a permutation `π` of `T` fixes `d` and `σ` permutes `S` as `π` on active and `g` on inactive
labels (`∀ s, f (σ s) = Sum.map π g (f s)`), then `V` intertwines `σ` with `π ⊗ g`
(`basisMatrix_mul_embed`, `prepare_bind_relabel`). Preparing by `V` is a lossless gate (`prepare`);
undoing it applies the adjoint `V†`, a subisometry (`unprepare`), so the workspace is returned
without a partial trace and without measuring the active/inactive flag. The three steps compose to
the relabelling by `σ` (`route`), on an arbitrary entangled frame (`route_frame`).

The dummy used by the games is `|i₀⟩ ⊗ |+⟩` on `I × Y` (`plus`): the uniform superposition of
responses is fixed by every XOR/translation oracle permutation (`plus_oracleEquiv`).
-/

open Matrix
open scoped ComplexOrder

namespace Quantum.Routing

open SubInstrument DSubInstrument

variable {S T N : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype N] [DecidableEq N]

/-- The amplitude `⟨x| V |s⟩` as a function of the label `f s`: an active label `inl t` sits at
`(t, none)`, an inactive label `inr n` at `d ⊗ |some n⟩`. -/
def cell (d : T → ℂ) : T × Option N → T ⊕ N → ℂ
  | (t, none), .inl t' => if t = t' then 1 else 0
  | (t, some n), .inr m => if n = m then d t else 0
  | (_, none), .inr _ => 0
  | (_, some _), .inl _ => 0

/-- The routing isometry of the classification `f` with inactive dummy `d`. -/
def embed (f : S → T ⊕ N) (d : T → ℂ) : Matrix (T × Option N) S ℂ :=
  Matrix.of fun x s ↦ cell d x (f s)

@[simp]
theorem embed_apply (f : S → T ⊕ N) (d : T → ℂ) (x : T × Option N) (s : S) :
    embed f d x s = cell d x (f s) :=
  rfl

/-- The columns of the routing isometry are orthonormal, label by label. -/
theorem sum_star_cell_mul_cell {d : T → ℂ} (hd : ∑ t, star (d t) * d t = 1) (a b : T ⊕ N) :
    ∑ x : T × Option N, star (cell d x a) * cell d x b = if a = b then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rcases a with t | n <;> rcases b with t' | m
  · simp [cell, eq_comm]
  · simp [cell]
  · simp [cell]
  · simp only [cell, Sum.inr.injEq, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite,
      mul_zero, zero_add]
    by_cases h : n = m
    · subst h
      simpa using hd
    · simp [h, Ne.symm h]

variable {f : S → T ⊕ N} {d : T → ℂ}

/-- The routing matrix is an isometry. -/
theorem embed_isometry (hf : Function.Injective f) (hd : ∑ t, star (d t) * d t = 1) :
    (embed f d)ᴴ * embed f d = 1 := by
  refine Matrix.ext fun s s' ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, embed_apply]
  rw [sum_star_cell_mul_cell hd]
  exact if_congr hf.eq_iff rfl rfl

/-- `V V†` is idempotent: the projector onto the range of the routing isometry. -/
theorem embed_mul_conjTranspose_idem (hf : Function.Injective f)
    (hd : ∑ t, star (d t) * d t = 1) :
    embed f d * (embed f d)ᴴ * (embed f d * (embed f d)ᴴ) = embed f d * (embed f d)ᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embed f d)ᴴ, embed_isometry hf hd, Matrix.one_mul]

/-- The adjoint of the routing isometry is a contraction. -/
theorem posSemidef_one_sub_embed (hf : Function.Injective f) (hd : ∑ t, star (d t) * d t = 1) :
    (1 - ((embed f d)ᴴ)ᴴ * (embed f d)ᴴ).PosSemidef := by
  set V := embed f d
  have hP : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, embed_mul_conjTranspose_idem hf hd, sub_self, sub_zero]
  rw [conjTranspose_conjTranspose, ← hP]
  exact posSemidef_conjTranspose_mul_self _

variable (f d)

/-- Prepare the routed form: the lossless gate of the routing isometry. -/
noncomputable def prepare (hf : Function.Injective f) (hd : ∑ t, star (d t) * d t = 1) :
    SubInstrument S (T × Option N) Unit :=
  ofIsometry (embed f d) (embed_isometry hf hd)

/-- Undo the routing: the one-outcome subinstrument of the adjoint `V†`, a subisometry. It loses
exactly the weight outside the range of `V`, and discards nothing. -/
noncomputable def unprepare (hf : Function.Injective f) (hd : ∑ t, star (d t) * d t = 1) :
    SubInstrument (T × Option N) S Unit :=
  ofMap (MatrixMap.conj (embed f d)ᴴ) (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (posSemidef_one_sub_embed hf hd))

variable {f d} (hf : Function.Injective f) (hd : ∑ t, star (d t) * d t = 1)

theorem branch_prepare (u : Unit) :
    (prepare f d hf hd).branch u = MatrixMap.conj (embed f d) :=
  rfl

theorem branch_unprepare (u : Unit) :
    (unprepare f d hf hd).branch u = MatrixMap.conj (embed f d)ᴴ :=
  rfl

theorem lossless_prepare : (prepare f d hf hd).Lossless :=
  lossless_ofIsometry _ _

/-- Undoing a preparation returns the original state exactly. -/
theorem prepare_bind_unprepare :
    ((prepare f d hf hd).bind fun _ ↦ unprepare f d hf hd) = SubInstrument.pure () :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    rw [branch_bind_unit, branch_prepare, branch_unprepare, ← MatrixMap.conj_mul,
      embed_isometry hf hd, MatrixMap.conj_one, branch_pure_self]

/-- The relabelling-compatibility of labels with the dummy. -/
theorem cell_symm {π : Equiv.Perm T} {g : Equiv.Perm N} (hπ : ∀ t, d (π t) = d t)
    (x : T × Option N) (a : T ⊕ N) :
    cell d ((π.prodCongr g.optionCongr).symm x) a = cell d x (Sum.map π g a) := by
  obtain ⟨t, _ | n⟩ := x <;> rcases a with t' | m
  · change cell d (π.symm t, none) (.inl t') = cell d (t, none) (.inl (π t'))
    simp only [cell, Equiv.symm_apply_eq]
  · rfl
  · rfl
  · change cell d (π.symm t, some (g.symm n)) (.inr m) = cell d (t, some n) (.inr (g m))
    simp only [cell, Equiv.symm_apply_eq]
    rw [← hπ (π.symm t), Equiv.apply_symm_apply]

/-- The routing isometry intertwines `σ` on `S` with `π ⊗ g` on `T × Option N`. -/
theorem basisMatrix_mul_embed {π : Equiv.Perm T} {g : Equiv.Perm N} {σ : Equiv.Perm S}
    (hπ : ∀ t, d (π t) = d t) (hσ : ∀ s, f (σ s) = Sum.map π g (f s)) :
    basisMatrix (π.prodCongr g.optionCongr) * embed f d = embed f d * basisMatrix σ := by
  ext x s
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply, embed_apply, embed_apply, hσ,
    cell_symm hπ]

/-- Preparing then permuting the routed form is permuting the source then preparing. -/
theorem prepare_bind_relabel {π : Equiv.Perm T} {g : Equiv.Perm N} {σ : Equiv.Perm S}
    (hπ : ∀ t, d (π t) = d t) (hσ : ∀ s, f (σ s) = Sum.map π g (f s)) :
    ((prepare f d hf hd).bind fun _ ↦ relabel (π.prodCongr g.optionCongr)) =
      (relabel σ).bind fun _ ↦ prepare f d hf hd :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    rw [branch_bind_unit, branch_bind_unit, branch_prepare, branch_relabel, branch_relabel,
      ← MatrixMap.conj_mul, ← MatrixMap.conj_mul, basisMatrix_mul_embed hπ hσ]

/-- Prepare, permute the query register by `π` (fixing the dummy) and the workspace label by
`g`, and undo: exactly the relabelling `σ` of the source. -/
theorem route {π : Equiv.Perm T} {g : Equiv.Perm N} {σ : Equiv.Perm S}
    (hπ : ∀ t, d (π t) = d t) (hσ : ∀ s, f (σ s) = Sum.map π g (f s)) :
    ((prepare f d hf hd).bind fun _ ↦
        (relabel (π.prodCongr g.optionCongr)).bind fun _ ↦ unprepare f d hf hd) = relabel σ :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    rw [branch_bind_unit, branch_bind_unit, branch_prepare, branch_relabel, branch_unprepare,
      branch_relabel, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul, Matrix.mul_assoc,
      basisMatrix_mul_embed hπ hσ, ← Matrix.mul_assoc,
      embed_isometry hf hd, Matrix.one_mul]

/-- `route` on an arbitrary right frame `F`, which may be entangled with the source. -/
theorem route_frame {π : Equiv.Perm T} {g : Equiv.Perm N} {σ : Equiv.Perm S}
    (hπ : ∀ t, d (π t) = d t) (hσ : ∀ s, f (σ s) = Sum.map π g (f s))
    (F : Type*) [Fintype F] [DecidableEq F] :
    (((prepare f d hf hd).frame F).bind fun _ ↦
        (relabel ((π.prodCongr g.optionCongr).prodCongr (Equiv.refl F))).bind fun _ ↦
          (unprepare f d hf hd).frame F) = (relabel σ).frame F := by
  rw [← SubInstrument.frame_relabel, ← SubInstrument.frame_bind, ← SubInstrument.frame_bind,
    route hf hd hπ hσ]

/-- `route` with the workspace untouched and the query permutation framed by the workspace. -/
theorem route_one {π : Equiv.Perm T} {σ : Equiv.Perm S} (hπ : ∀ t, d (π t) = d t)
    (hσ : ∀ s, f (σ s) = Sum.map π id (f s)) :
    ((prepare f d hf hd).bind fun _ ↦
        ((relabel π).frame (Option N)).bind fun _ ↦ unprepare f d hf hd) = relabel σ := by
  have h := route (g := Equiv.refl N) hf hd hπ hσ
  rwa [Equiv.optionCongr_refl, ← SubInstrument.frame_relabel] at h

/-- `route_one` on an arbitrary right frame `F`, which may be entangled with the source. -/
theorem route_one_frame {π : Equiv.Perm T} {σ : Equiv.Perm S} (hπ : ∀ t, d (π t) = d t)
    (hσ : ∀ s, f (σ s) = Sum.map π id (f s)) (F : Type*) [Fintype F] :
    (((prepare f d hf hd).frame F).bind fun _ ↦
        (((relabel π).frame (Option N)).frame F).bind fun _ ↦ (unprepare f d hf hd).frame F) =
      (relabel σ).frame F := by
  rw [← SubInstrument.frame_bind, ← SubInstrument.frame_bind, route_one hf hd hπ hσ]

/-! ## The `|i₀⟩ ⊗ |+⟩` dummy -/

section plus

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]

/-- The dummy `|i₀⟩ ⊗ |+⟩`: a fixed query input and the uniform superposition of responses. -/
noncomputable def plus (i0 : I) (p : I × Y) : ℂ :=
  if p.1 = i0 then ((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) else 0

/-- The dummy is a unit vector. -/
theorem plus_norm [Nonempty Y] (i0 : I) : ∑ p : I × Y, star (plus i0 p) * plus i0 p = 1 := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp only [plus, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hY.le, mul_inv_cancel₀ hY.ne', Complex.ofReal_one]

/-- Every translation oracle permutation fixes `|i₀⟩ ⊗ |+⟩`. -/
theorem plus_oracleEquiv [AddGroup Y] (i0 : I) (G : I → Y) (p : I × Y) :
    plus i0 (oracleEquiv G p) = plus i0 p :=
  rfl

end plus

end Quantum.Routing

end
