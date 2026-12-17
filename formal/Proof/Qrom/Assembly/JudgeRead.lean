module

public import Proof.Qrom.Assembly.WindowCut
public import Proof.Quantum.Read.NoBot

@[expose] public section

/-!
# Reads of the record runtime in the decompressed basis

In the decompressed basis (conjugation by `compressReg`) a read of cell `z` of `h` that keeps the
memory is diagonal: the branch with outcome `(o, m)` keeps exactly the registers whose memory is
`m` and whose read value at `z` (the hardwired value, or the database value) is `o`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Stopped
open scoped Kronecker

section kraus

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}
  [Fintype M] [DecidableEq M]

/-- The read value of cell `z` of `h` in a register: hardwired, else the database. -/
def rv (z : Z) (s : HwReg X Z M) : Option X := (s.2.1.1 z).or (s.1.1 z)

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]

/-- **A read that keeps the memory is diagonal in the decompressed basis.** -/
theorem compress_readKrausH (z : Z) (upd : M → Option X → M) (hk : ∀ m o, upd m o = m)
    (r : Option X × M) :
    compressReg X Z M * readKrausH z upd r * compressReg X Z M =
      diagonal fun s ↦ if s.2.2 = r.2 ∧ rv z s = r.1 then 1 else 0 := by
  have h1 : (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ) =
      1 ⊗ₖ 1 := one_kronecker_one.symm
  rw [compressReg, readKrausH, kron_one_mul_clsKraus_mul_kron_one]
  simp_rw [h1, compressDbs_mul_kron_mul_compressDbs, compressAll_mul_cellRead_mul_compressAll,
    Matrix.mul_one, compressAll_mul_self]
  clear h1
  ext ⟨D', b'⟩ ⟨D, b⟩
  rw [clsKraus_apply, diagonal_apply]
  simp only [hk, kroneckerMap_apply, diagonal_apply, Matrix.one_apply, rv]
  by_cases hm : b.2 = r.2
  · by_cases hb : b' = b
    · subst hb
      have hb' : b' = (b'.1, r.2) := Prod.ext rfl hm
      by_cases hD : D' = D
      · subst hD
        simp [hm, ← hb']
      · rcases D' with ⟨a', c'⟩
        rcases D with ⟨a, c⟩
        by_cases ha : a' = a
        · subst ha
          have hc : c' ≠ c := fun h ↦ hD (by rw [h])
          simp [hc]
          intro _ _ h2 h1
          exact absurd (Prod.ext h1 h2) hc
        · simp [ha]
    · have hb' : ¬ b' = (b.1, r.2) := fun h ↦ hb (h.trans (Prod.ext rfl hm.symm))
      simp [hm, hb', hb]
  · simp only [hm, false_and, ite_false]
    split_ifs with h h'
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd h'.1 hm
    · exact (ite_eq_right_iff.2 fun hh ↦ absurd hh h').symm
    · rfl

section run

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {good : LazyProg X Z S D → Prop}
  (v : (s : S) → D s) (m₀ : Finset S × M) (B : QReg)

omit [Fintype S] [DecidableEq S] in
/-- The relabellings of a call through a trivial port register. -/
theorem unit_kraus_eq {H : Type} [Fintype H] [DecidableEq H] (K : Matrix H H ℂ) :
    (basisMatrix (Equiv.uniqueProd B Unit) ⊗ₖ (1 : Matrix H H ℂ)) *
        (basisMatrix (queryEquivOut Unit H B) *
          (((1 : Matrix Unit Unit ℂ) ⊗ₖ K) ⊗ₖ (1 : Matrix B B ℂ)) *
            basisMatrix (queryEquivIn (Equiv.uniqueProd B Unit).symm H)) =
      (1 : Matrix B B ℂ) ⊗ₖ K := by
  ext ⟨b, s⟩ ⟨b', s'⟩
  simp [Matrix.mul_apply, basisMatrix, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, queryEquivIn, queryEquivOut, Equiv.uniqueProd]
  by_cases hb : b = b' <;> simp [hb]

theorem realize_readH (z : Z) (upd : M → Option X → M) :
    realizeT v (readLiftQ good (readCall (.readH z upd) B)) =
      QuantumComp₂.queryBind (spec := recHwSpec X Z S M) (L := LocalSig.instruments)
        (.inl (.inl (.inr (liftRead (.readH z upd))))) B (Equiv.uniqueProd B Unit).symm
        (fun r ↦ (QComp.act (A := QReg.of (Unit × B)) (B := B)
          (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦
            QuantumComp₂.pure ((r.1, r.2.2) : Option X × M)) :=
  rfl

/-- **The run of a realized read of `h`**: the Kraus maps of the lifted read beside the
workspace, the outcome read back with the inner memory. -/
theorem branch_readH (z : Z) (upd : M → Option X → M) (a : Option X × M)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
        (realizeT v (readLiftQ good (readCall (.readH z upd) B)))).branch a ρ =
      ∑' r : Option X × (Finset S × M), if (r.1, r.2.2) = a then
        MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ readKrausH z (fun m o ↦ (m.1, upd m.2 o)) r) ρ
      else 0 := by
  rw [realize_readH]
  erw [run₂_queryBind, DSubInstrument.branch_bind_apply]
  refine tsum_congr fun r ↦ ?_
  erw [run₂_act_bind, DSubInstrument.branch_bind_unit, run₂_pure, branch_pure_eq_ite,
    queryStep_branch_eq_conj _ (hwReadStep_branch (liftRead (S := S) (.readH z upd)) r)]
  split_ifs with h h' h''
  · erw [LinearMap.id_comp, DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel,
      MatrixMap.amplify_conj]
    refine (LinearMap.congr_fun (MatrixMap.conj_mul _ _) ρ).symm.trans
      (congrArg (MatrixMap.conj · ρ) ?_)
    exact unit_kraus_eq _ _
  · exact absurd h.symm h'
  · exact absurd h''.symm h
  · erw [LinearMap.zero_comp, LinearMap.zero_apply]
    rfl

end run

end kraus

end leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead
