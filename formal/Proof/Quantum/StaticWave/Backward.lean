module

public import Proof.Quantum.StaticWave.Reserve
public import Proof.Quantum.Private.Memo

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

/-- The side state records semantic information (e.g. which views and rows
were disclosed). It is not an additional register exposed to the program. -/
structure Account (J : QReg) (H : Type) where
  valid : ∀ {A : QReg}, H → Log → Memo → ℕ → ℕ → SubState (A × J) → Prop
  bank : ∀ {A : QReg}, H → ℕ → SubState (A × J) → ℝ≥0∞
  rate : H → ℕ → ℝ≥0∞
  verify : ℝ≥0∞
  fixed : ℝ≥0∞
  step : ℝ≥0∞

variable {A B C J : QReg} {H : Type} (a : Account J H)

noncomputable def Account.bound (h : H) (q s : ℕ) (ρ : SubState (A × J)) :=
  reserve (a.bank h s ρ) (a.rate h s * wt ρ) (wt ρ) (a.verify + q) (a.fixed + s * a.step)

/-- Lifting a local measurement: the observable on the oracle register is
unchanged in aggregate, and the residual query and signing budgets are shared. -/
theorem Account.local_step {ι : Type} {Y : ι → QReg} {h : H} {q s : ℕ} {ρ : SubState (A × J)}
    (d : DSubInstrument (A × J) ι (fun i ↦ Y i × J))
    (hd : (∑' i, a.bank (A := Y i) h s (d.post ρ i)) ≤ a.bank h s ρ)
    {f : ι → ℝ≥0∞} (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) h q s (d.post ρ i)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ a.bound h q s ρ :=
  (reserve_branches (p := fun i ↦ a.bank (A := Y i) h s (d.post ρ i)) d ρ (a.rate h s) hf).trans
    (reserve_mono hd le_rfl le_rfl le_rfl le_rfl)

theorem Account.direct_step {h : H} {q s : ℕ} (hq : 1 ≤ q) {ρ : SubState (A × J)}
    {σ : SubState (B × J)} (hm : wt σ ≤ wt ρ)
    (hd : a.bank h s σ ^ (2⁻¹ : ℝ) ≤ a.bank h s ρ ^ (2⁻¹ : ℝ) + (a.rate h s * wt ρ) ^ (2⁻¹ : ℝ)) :
    a.bound h (q-1) s σ ≤ a.bound h q s ρ := by
  have he : a.verify + (q : ℝ≥0∞) = a.verify + ((q-1 : ℕ) : ℝ≥0∞) + 1 := by
    rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hq]
  unfold Account.bound
  rw [he]
  exact (reserve_mono le_rfl (mul_le_mul_right hm _) hm le_rfl le_rfl).trans (reserve_spend _ _ hd)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M β : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : Output → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (book : Account R.D H)

/-- A reply may contain no signature. The budget drops on every request;
only the miss path projects the prior window and updates the base. -/
noncomputable def issue {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E)
    (t : Memo) (ρ : SubState (A × R.D))
    (k : Memo → Resp → SubState ((U × E) × R.D) → ℝ≥0∞) :=
  match t m with
  | some w => ∑' r, k t r ((request R v sg m E e w).post ρ r)
  | none => avg fun w ↦ ∑' r, k (Function.update t m (some w)) r
      ((request R v sg m E e w).post (retain (G A m w) ρ) r)

def IssueRule : Prop :=
  ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (h : H) (l : Log)
    (t : Memo) (q s : ℕ) (ρ : SubState (A × R.D)),
    1 ≤ s → book.valid h l t q s ρ →
    ∀ k : Memo → Resp → SubState ((U × E) × R.D) → ℝ≥0∞, (∀ t' r, Payoff (k t' r)) →
      (∀ t' r h' τ, book.valid (A := QReg.of (U × E)) h' (l ++ [(m,r)]) t' q (s-1) τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤ book.bound (A := QReg.of (U × E)) h' q (s-1) τ) →
      issue R v sg G m E e t ρ k ^ (2⁻¹ : ℝ) ≤ book.bound h q s ρ

structure Rules : Prop where
  leaf : ∀ (o : Output) h t q s (ρ : SubState (U × R.D)), book.valid h o.2 t q s ρ →
    (R.run₂ .instruments (suffix o)).outcomeMeasure ρ W ^ (2⁻¹ : ℝ) ≤ book.bound h q s ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l t q s (ρ : SubState (A × R.D)),
    book.valid h l t q s ρ → let d := (LocalSig.Interp.instruments o).frame R.D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h l t q s (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤ book.bank h s ρ
  oracle : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E) h l t q s
    (ρ : SubState (A × R.D)), 1 ≤ q → book.valid h l t q s ρ →
    let σ := (R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ ()
    book.valid (A := QReg.of (wires ports X Z i × E)) h l t (q-1) s σ ∧
    book.bank (A := QReg.of (wires ports X Z i × E)) h s σ ^ (2⁻¹ : ℝ) ≤
      book.bank h s ρ ^ (2⁻¹ : ℝ) + (book.rate h s * wt ρ) ^ (2⁻¹ : ℝ)
  requestStep : IssueRule R v sg G book

end leanSphincs.QuantumGame.StaticWave.Cut
