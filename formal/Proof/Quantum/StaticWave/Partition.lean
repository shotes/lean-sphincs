module

public import Proof.Quantum.StaticWave.Continuation

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

/-- `none` denotes the projection onto the full span of the good sectors.
Only the final trace is split. An entangled input matrix need not be a
mixture of its diagonal blocks. -/
structure Partition (J : QReg) (ι : Type) where
  cut : ∀ {A : QReg}, Option ι → SubState (A × J) → SubState (A × J)
  split : ∀ {A : QReg} (ρ : SubState (A × J)), wt (cut none ρ) = ∑' i, wt (cut (some i) ρ)

variable {ι α β : Type} {A B C J : QReg} (P : Partition J ι)

def Partition.preserves (d : SubInstrument (A × J) (B × J) α) :=
  ∀ i (ρ : SubState (A × J)) r, d.post (P.cut i ρ) r = P.cut (A := B) i (d.post ρ r)

theorem Partition.terminal [MeasurableSpace α] (d : SubInstrument (A × J) (B × J) α)
    (hd : P.preserves (A := A) (B := B) d) {W : Set α} (hW : MeasurableSet W) (ρ : SubState (A × J)) :
    d.outcomeMeasure (P.cut none ρ) W = ∑' i, d.outcomeMeasure (P.cut (some i) ρ) W := by
  simp only [DSubInstrument.outcomeMeasure_apply _ _ hW]
  change (∑' r, wt (d.post (P.cut none ρ) r) * W.indicator 1 r) =
    ∑' i, ∑' r, wt (d.post (P.cut (some i) ρ) r) * W.indicator 1 r
  rw [tsum_comm]
  refine tsum_congr fun r ↦ ?_
  unfold preserves at hd
  simp only [hd, P.split, ENNReal.tsum_mul_right]

theorem Partition.across (d : SubInstrument (A × J) (B × J) α)
    (hd : P.preserves (A := A) (B := B) d) (f : α → SubState (B × J) → ℝ≥0∞)
    (hf : ∀ r σ, f r (P.cut (A := B) none σ) = ∑' i, f r (P.cut (A := B) (some i) σ))
    (ρ : SubState (A × J)) :
    (∑' r, f r (d.post (P.cut none ρ) r)) = ∑' i, ∑' r, f r (d.post (P.cut (some i) ρ) r) := by
  rw [tsum_comm]
  unfold preserves at hd
  simp only [hd]
  exact tsum_congr fun r ↦ hf r _

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good)) (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (parts : Partition R.D ι)

structure Compatible : Prop where
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) i (ρ : SubState (A × R.D)) b,
    let d := (LocalSig.Interp.instruments o).frame R.D
    d.post (parts.cut i ρ) b = parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b)
  direct : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E),
    parts.preserves (A := A) (B := QReg.of (wires ports X Z i × E))
      (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
  sign : ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) w,
    parts.preserves (A := A) (B := QReg.of (U × E)) (request R v sg m E e w)
  clear : ∀ {A : QReg} (m : Req) w i (ρ : SubState (A × R.D)),
    retain (G A m w) (parts.cut i ρ) = parts.cut i (retain (G A m w) ρ)
  final : ∀ a, parts.preserves (A := B) (B := C) (R.run₂ .instruments (suffix a))

variable (hc : Compatible ports R v sg suffix G parts) (hW : MeasurableSet W)

include hc hW in
theorem pruned_partition (x : QComp (spec (wires ports X Z)) A B α) (t : Memo)
    (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G x t (parts.cut none ρ) =
      ∑' i, pruned ports R v sg suffix W G x t (parts.cut (some i) ρ) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact parts.terminal _ (hc.final a) hW ρ
  | primBind A B o k ih =>
    let d := (LocalSig.Interp.instruments o).frame R.D
    let f := fun b ↦ pruned ports R v sg suffix W G (k b) t
    change (∑' b, f b (d.post (parts.cut none ρ) b)) =
      ∑' i, ∑' b, f b (d.post (parts.cut (some i) ρ) b)
    rw [tsum_comm]
    simp_rw [show ∀ i b, d.post (parts.cut i ρ) b =
      parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b) from fun i b ↦ hc.prim o i ρ b]
    exact tsum_congr fun b ↦ ih b suffix hc t (d.post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact parts.across (A := A) (B := QReg.of (wires ports X Z i × E)) _
        (hc.direct i E e) (fun r ↦ pruned ports R v sg suffix W G (k r) t)
        (fun r ↦ ih r suffix hc t) ρ
    | sign m =>
      have split (w : Word) (t' : Memo) (σ : SubState (A × R.D)) :
          (∑' r, pruned ports R v sg suffix W G (k r) t'
            ((request R v sg m E e w).post (parts.cut none σ) r)) =
          ∑' i, ∑' r, pruned ports R v sg suffix W G (k r) t'
            ((request R v sg m E e w).post (parts.cut (some i) σ) r) := by
        exact parts.across (A := A) (B := QReg.of (U × E)) _ (hc.sign m E e w)
          (fun r ↦ pruned ports R v sg suffix W G (k r) t') (fun r ↦ ih r suffix hc t') σ
      let pay := fun (w : Word) (t' : Memo) (σ : SubState (A × R.D)) ↦
        ∑' r, pruned ports R v sg suffix W G (k r) t' ((request R v sg m E e w).post σ r)
      let next := fun σ ↦ match t m with
        | some w => pay w t σ
        | none => avg fun w ↦ pay w (Function.update t m (some w)) (retain (G A m w) σ)
      have he (σ : SubState (A × R.D)) : pruned ports R v sg suffix W G
          (QuantumComp₂.queryBind (.sign m) E e k) t σ = next σ := by
        erw [pruned.eq_4 ports R v sg suffix W G A t σ m E e (fun b ↦ k b.down)]
        unfold next
        cases t m <;> rfl
      refine (he _).trans (Eq.trans ?_ (tsum_congr fun i ↦ (he (parts.cut (some i) ρ)).symm))
      unfold next
      cases t m with
      | some w => exact split w t ρ
      | none =>
        dsimp only
        rw [← avg_tsum]
        simp_rw [hc.clear]
        exact avg_congr fun w ↦ split w _ _

end leanSphincs.QuantumGame.StaticWave.Cut
