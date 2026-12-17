module

public import Proof.Qrom.Assembly.Exposure
public import Proof.Qrom.Assembly.WindowFree

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Spec Security Security.Graph Security.PrunedGraph Concrete QuantumBridge _root_.Quantum.Qrom
  _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment StaticWave.Cut
  _root_.Quantum _root_.Quantum.QuantumRuntime Stopped
open scoped ENNReal Classical

variable [Params]
  (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  (root : Digest) (ex : Address → Prop) (sel : SelMem) (hard static : Address → Prop)

noncomputable def rateH (d : Multiset ForsPrice.View) : ℝ≥0∞ := (2 ^ 160)⁻¹ + ForsPrice.price d

theorem rateH_ne_top (d : Multiset ForsPrice.View) : rateH d ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨by simp, ForsPrice.price_ne_top d⟩

theorem covers_increase {d d' : Multiset ForsPrice.View} (hd : d ≤ d') {y : DigestResponse}
    (h : Covers (keptLeaves d) y) : Covers (keptLeaves d') y := by
  refine ⟨h.1, fun κ ↦ ?_⟩
  obtain ⟨hu,t,ht,he⟩ := Finset.mem_filter.mp (h.2 κ)
  exact Finset.mem_filter.mpr ⟨hu,t,Multiset.mem_of_le hd ht,he⟩

theorem badH_increase {d d' : Multiset ForsPrice.View} (hd : d ≤ d') :
    BadH (M := Finset Coordinates.Coord × Selector.Memory)
      P ots fts sur v root (keptLeaves d) ex sel hard static ⊆
    BadH P ots fts sur v root (keptLeaves d') ex sel hard static := by
  rintro x ⟨z,y,hr,hy⟩
  refine ⟨z,y,hr,?_⟩
  rcases hy with (((hs | hc) | he) | hl)
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr ⟨hc.1,hc.2.1,covers_increase hd hc.2.2⟩))
  · exact .inl (.inr he)
  · exact .inr hl

theorem badH_decrease {d : Multiset ForsPrice.View} {ex' hard' : Address → Prop}
    (hex : ∀ z, ex z → ex' z) (hh : ∀ z, hard z → hard' z) {x x' : Store}
    (heq : ∀ z, ¬hard' z → ¬ex' z → ¬static z → unionH x' z = unionH x z)
    (hoff : ∀ z, hard' z ∨ ex' z ∨ static z →
      tgtH P ots fts sur v root (keptLeaves d) ex' sel hard' static z = ∅)
    (hf : x' ∈ BadH P ots fts sur v root (keptLeaves d) ex' sel hard' static) :
    x ∈ BadH P ots fts sur v root (keptLeaves d) ex sel hard static := by
  obtain ⟨z,y,hr,hy⟩ := hf
  have hz : ¬ (hard' z ∨ ex' z ∨ static z) := fun he ↦ (Set.notMem_empty y) (hoff z he ▸ hy)
  simp only [not_or] at hz
  refine ⟨z,y,(heq z hz.1 hz.2.1 hz.2.2).symm.trans hr,?_⟩
  rcases hy with (((hs | hc) | he) | hl)
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr ⟨hc.1,mt (hex z) hc.2.1,hc.2.2⟩))
  · exact .inl (.inr he)
  · exact .inr ⟨mt (hh z) hl.1,hl.2⟩

noncomputable def bankH {A : QReg} (d : Multiset ForsPrice.View) (s : ℕ)
    (ρ : SubState (A × Store)) : ℝ≥0∞ :=
  predicted (fun t ↦ BadH P ots fts sur v root (keptLeaves t) ex sel hard static) d s ρ

private theorem finite_ceiling {α : Type} [Fintype α] (f : α → ℕ) : ∃ n, ∀ x, f x ≤ n :=
  ⟨Finset.univ.sup f, fun x ↦ Finset.le_sup (f := f) (Finset.mem_univ x)⟩

theorem bankH_access {A : QReg} (d : Multiset ForsPrice.View) (s : ℕ)
    (ρ : SubState (A × Store)) (i : SpongePort) (E : QReg) (e : A ≃ spongeIn DigestResponse Address i × E) :
    bankH P ots fts sur v root ex sel hard static (A := QReg.of (spongeIn DigestResponse Address i × E))
        d s (accessed empty i E e ρ) ^ (2⁻¹ : ℝ) ≤
      bankH P ots fts sur v root ex sel hard static d s ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun t ↦ 6 * rateH t) d s * wt ρ) ^ (2⁻¹ : ℝ) := by
  obtain ⟨n,hn⟩ := finite_ceiling (fun x : Store ↦ dbGrade x.1)
  refine predicted_access empty i E e ρ
    (fun t ↦ BadH P ots fts sur v root (keptLeaves t) ex sel hard static)
    d s (N := n) rateH ?_ rateH_ne_top ?_ ?_
  · exact fun _ W m ↦ upClosed_slice_cellTargetBad W m
  · exact fun t W m ↦ freshBound_badH P ots fts sur v root ex sel hard static t W m (n+1)
  · exact fun x y _ ↦ ⟨hn x.2, hn y.2⟩

theorem tgtH_exempt (S : KeptDisclosures) {z : Address} (hz : DigestCell P root z) (he : ex z) :
    tgtH P ots fts sur v root S ex sel hard static z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y (((hs | hc) | henc) | hl)
  · obtain ⟨m,r,rfl⟩ := hz
    have h := messageDigestInput_length' P root m r
    have hle : (messageDigestInput P root m r).length ≤ 842 := by rw [h, hashBytes_eq]; decide
    unfold structTgt at hs
    rw [unaddr_address hle, targets_length _ _ _ h] at hs
    exact Finset.notMem_empty _ hs
  · exact hc.2.1 he
  · obtain ⟨K,hK,-⟩ := henc.2
    exact not_digestCell_of_encCell root hK hz
  · obtain ⟨-,t,rfl,-⟩ := hl
    exact no_digest_at_cell P ots fts sur v root t hz

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
