module

public import Proof.Qrpm.Assembly.JudgeBookLeaf

@[expose] public section

/-!
# Decompressed support of the book state

From `Book.State`, the decompressed form of the state is supported on registers with no empty
cell, a safe hardwired register, the triple sector of `t` on `reg`, no hardwired cell of `reg`,
and the page event of `L` (`supp_of_state`). This is the `hsupp` hypothesis of `leaf_of_held`
for `Inv j := Deploy.SafeW … j.batches` and `I j L := secSet3 ∧ OffW ∧ PageD L`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Matrix Paths Core Spec Private Stopped StaticWave StaticWave.Triple GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial Judge
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal Kronecker

section generic

variable {X₀ Z₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [AddCommGroup X₀] [AddCommGroup Z₀] {N : Type} [Fintype N] [DecidableEq N]
  {A : Type} [Fintype A] [DecidableEq A]

/-- Support on a property of the hardwired register and memory passes to the decompressed form. -/
theorem dsupp_snd (φ : Hw X₀ Z₀ × N → Prop) {ρ : Matrix (A × HwReg X₀ Z₀ N) (A × HwReg X₀ Z₀ N) ℂ}
    (h : QuerySupportedOn (fun a : A × HwReg X₀ Z₀ N ↦ a.2) {s | φ s.2} ρ) :
    QuerySupportedOn (fun a : A × HwReg X₀ Z₀ N ↦ a.2) {s | φ s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) ρ) :=
  QuerySupportedOn.conj h fun m' m hK hm ↦ by
    show φ m'.2.2
    rw [one_kron_compressReg_ne_zero hK]
    exact hm

/-- An operator fixed by a decompressed projector is decompressed-supported on its set. -/
theorem dsupp_decProj (E : Set (HwReg X₀ Z₀ N)) [DecidablePred (· ∈ E)]
    {σ : Matrix (A × HwReg X₀ Z₀ N) (A × HwReg X₀ Z₀ N) ℂ}
    (h : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj E) σ = σ) :
    QuerySupportedOn (fun a : A × HwReg X₀ Z₀ N ↦ a.2) E
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) σ) := by
  have hP : (1 : Matrix A A ℂ) ⊗ₖ hwDecProj E =
      ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) *
        ((1 : Matrix A A ℂ) ⊗ₖ diagonal (fun s : HwReg X₀ Z₀ N ↦ if s ∈ E then (1 : ℂ) else 0)) *
          ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) := by
    rw [hwDecProj, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hCC : ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) *
      ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  have e : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) σ =
      MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ
        diagonal (fun s : HwReg X₀ Z₀ N ↦ if s ∈ E then (1 : ℂ) else 0))
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X₀ Z₀ N) σ) := by
    conv_lhs => rw [← h]
    rw [hP, ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← LinearMap.comp_apply,
      ← MatrixMap.conj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
  rw [e, one_kronecker_diagonal_ind]
  refine QuerySupportedOn.conj (querySupportedOn_univ (fun a : A × HwReg X₀ Z₀ N ↦ a.2) _)
    fun m' m hK _ ↦ ?_
  by_contra hn
  apply hK
  by_cases hmm : m' = m
  · subst hmm
    simp [hn]
  · simp [diagonal_apply_ne _ hmm]

theorem supp_inter {q : A → HwReg X₀ Z₀ N} {S T : Set (HwReg X₀ Z₀ N)} {ρ : Matrix A A ℂ}
    (hS : QuerySupportedOn q S ρ) (hT : QuerySupportedOn q T ρ) :
    QuerySupportedOn q (S ∩ T) ρ := fun m m' h ↦
  ⟨⟨(hS m m' h).1, (hT m m' h).1⟩, ⟨(hS m m' h).2, (hT m m' h).2⟩⟩

end generic

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The decompressed support of a book state.** -/
theorem supp_of_state {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (U × Store p M)} (hst : State π p P T y f t bs L ρ) :
    QuerySupportedOn (fun m : U × Store p M ↦ m.2)
      {s : Store p M | NoBotDb s.1 ∧ (Deploy.SafeW π p P T y f bs s.2.1 ∧
        (s ∈ secSet3 (Finset (@Paths.Joint.Coord p.params) × M) (reg π p P T y t) t ∧
          OffW (reg π p P T y t) s.2.1 ∧ s ∈ Trial.PageD π L))}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix) := by
  have hdec : ∀ G : Set (Store p M), DSupp G ρ.matrix →
      QuerySupportedOn (fun m : U × Store p M ↦ m.2) G
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
          compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix) := by
    intro G h
    unfold DSupp Supp Qrom.Assembly.Trial.dec at h
    rwa [MatrixMap.amplifyLeft_conj] at h
  have h1 := hdec _ hst.total
  have h2 := dsupp_snd (fun Wm ↦ Deploy.SafeW π p P T y f bs Wm.1) hst.safe
  have h3 := dsupp_decProj _ hst.fixed.1
  have h4 := dsupp_snd (fun Wm ↦ OffW (reg π p P T y t) Wm.1) hst.fixed.2
  have h5 := hdec _ hst.reads
  exact (supp_inter h1 (supp_inter h2 (supp_inter h3 (supp_inter h4 h5)))).mono
    fun s hs ↦ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

end leanSphincs.QuantumGame.Qrpm.Book
