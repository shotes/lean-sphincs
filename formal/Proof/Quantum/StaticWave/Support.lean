module

public import Proof.Quantum.StaticWave.Install
public import Proof.Quantum.Read.NoBot

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Support

open Matrix IPFunctor Stopped GraphSigner _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Kronecker

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {M : Type} {A B C : QReg} {α β : Type}

abbrev Book (X Z S : Type) := Hw X Z × Finset S
abbrev Reg (X Z S M : Type) := HwReg X Z (Finset S × M)

def proj (r : Reg X Z S M) : Book X Z S := (r.2.1, r.2.2.1)

/-- Track only the classical part visible to the one-source invariant. There is no
assumption that unmeasured database values or the adversary are basis states. -/
def advance (d : Book X Z S) : (recHwSpec X Z S M).Port → Book X Z S
  | .inl (.inr c) => (progUpdate c d.1, d.2)
  | .inr T => (d.1, d.2 ∪ T)
  | _ => d

def observe : (recHwSpec X Z S M).Port → Prop
  | .inl (.inl _) => True
  | _ => False

def pre (I : Book X Z S → Prop) (d : Book X Z S) : (recHwSpec X Z S M).Port → Prop
  | .inl (.inl (.inr c)) => I d ∧ ReadKeeps c
  | .inl (.inl (.inl _)) => I d
  | _ => True

variable (I : Book X Z S → Prop)

abbrev Tree (X Z S M : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (Ω : QReg → Type) (A : QReg) :=
  IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} (recHwSpec X Z S M)) Ω A

def Safe {Ω : QReg → Type} (Q : Book X Z S → Prop) :
    {A : QReg} → Tree X Z S M Ω A → Book X Z S → Prop
  | _, .pure _, d => Q d
  | _, .liftBind (.prim _) k, d => ∀ b, Safe Q (k b) d
  | _, .liftBind (.query i _ _) k, d => pre I d i ∧ ∀ b, Safe Q (k b) (advance d i)

variable {I} {Q R : Book X Z S → Prop} {d : Book X Z S}

theorem Safe.bind {Ω Ω' : QReg → Type} {x : Tree X Z S M Ω A}
    {k : ∀ u, Ω u → Tree X Z S M Ω' u} (h : Safe I Q x d)
    (hk : ∀ u a e, Q e → Safe I R (k u a) e) : Safe I R (x.bind k) d := by
  induction x using IFreeM.inductionOn generalizing d with
  | pure _ a => exact hk _ a d h
  | liftBind _ c k ih =>
    cases c with
    | prim => exact fun b ↦ ih b (h b)
    | query => exact ⟨h.1, fun b ↦ ih b (h.2 b)⟩

theorem Safe.bind₂ {x : QComp (recHwSpec X Z S M) A B α}
    {k : α → QComp (recHwSpec X Z S M) B C β} (h : Safe I Q x d)
    (hk : ∀ a e, Q e → Safe I R (k a) e) : Safe I R (x.bind k) d := by
  refine Safe.bind h fun u p e he ↦ ?_
  obtain ⟨eq, a⟩ := p
  subst eq
  exact hk a e he

theorem Safe.mono {Ω : QReg → Type} {x : Tree X Z S M Ω A} (h : Safe I Q x d)
    (hs : ∀ e, Q e → R e) : Safe I R x d := by
  induction x using IFreeM.inductionOn generalizing d with
  | pure => exact hs _ h
  | liftBind _ c k ih =>
    cases c with
    | prim => exact fun b ↦ ih b (h b)
    | query => exact ⟨h.1, fun b ↦ ih b (h.2 b)⟩

variable [Fintype S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]
  (m₀ : Finset S × M)

theorem step (i : (recHwSpec X Z S M).Port) (hp : pre I d i)
    (r : (recHwSpec X Z S M).Result i)
    (σ : Matrix ((recHwSpec X Z S M).In i × Reg X Z S M) ((recHwSpec X Z S M).In i × Reg X Z S M) ℂ)
    (hs : QuerySupportedOn (fun a ↦ proj a.2) {d} σ) :
    QuerySupportedOn (fun a ↦ proj a.2) {advance d i} (((runtimeR m₀).step i).branch r σ) := by
  rcases i with ((i | c) | c) | T
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change proj s' = d
    unfold proj
    rw [spongeHardwired_U_ne_zero_snd (hwEmpty X Z) m₀ i hk]
    exact h
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change proj s' = d
    have hl := hwReadKraus_ne_zero_keeps hp.2 r hk
    have hw : s'.2.1 = s.2.1 := by
      cases c <;> simp only [hwReadKraus, readKrausH, readKrausK, readKrausK'] at hk <;>
        rw [(clsKraus_ne_zero_cls (one_kronecker_ne_zero hk).2).2]
    unfold proj
    rw [hl, hw]
    exact h
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change proj s = d at h
    change proj s' = (progUpdate c d.1, d.2)
    rw [← h]
    unfold proj
    rw [hwProgKraus_ne_zero_snd c r hk]
  · refine hs.conj ?_
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change proj s = d at h
    change proj s' = (d.1, d.2 ∪ T)
    rw [← h]
    unfold proj
    rw [recKraus_ne_zero (u := u) (s := s) (u' := u') (s' := s') hk]

theorem safe_calls {Ω : QReg → Type} {x : Tree X Z S M Ω A} (hx : Safe I Q x d)
    (test : (recHwSpec X Z S M).Port → Prop) (ht : ∀ i, test i → observe i)
    {ρ : Matrix (A × Reg X Z S M) (A × Reg X Z S M) ℂ}
    (hρ : QuerySupportedOn (fun a ↦ proj a.2) {d} ρ) :
    (runtimeR m₀).ForallQueries .instruments (fun i _ σ ↦
      test i → ∀ a, ¬I (proj a.1.2) → σ a a = 0) x ρ := by
  induction x using QuantumComp.inductionOn generalizing d with
  | pure => trivial
  | primBind _ o k ih =>
    exact fun b ↦ ih b (hx (ULift.up b)) (QuerySupportedOn.amplify_snd (q := proj) hρ _)
  | queryBind _ i E ℓ k ih =>
    refine ⟨fun htest a hn ↦ ?_, fun r ↦ ih r (hx.2 (ULift.up r))
      (supportedOn_queryStep_of_step (runtimeR m₀) proj _ _ i (step m₀ i hx.1) E ℓ r hρ)⟩
    by_contra h
    have ha : proj a.1.2 = d := (supportedOn_callInput (runtimeR m₀) proj _ i E ℓ hρ a a h).1
    rw [ha] at hn
    have hp := hx.1
    have hobs := ht i htest
    rcases i with ((i | c) | c) | T
    · exact hn hp
    · exact hn hp.1
    · exact hobs.elim
    · exact hobs.elim

theorem safe_initial {Ω : QReg → Type} {x : Tree X Z S M Ω A}
    (hx : Safe I Q x (hwEmpty X Z, m₀.1))
    (test : (recHwSpec X Z S M).Port → Prop) (ht : ∀ i, test i → observe i)
    (σ : Matrix A A ℂ) :
    (runtimeR m₀).ForallQueries .instruments (fun i _ ρ ↦
      test i → ∀ a, ¬I (proj a.1.2) → ρ a a = 0) x
        (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  refine safe_calls m₀ hx test ht ?_
  intro a b h
  change (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty),
    hwEmpty X Z, m₀) : Reg X Z S M)).matrix) a b ≠ 0 at h
  rw [SubState.matrix_basis, kroneckerMap_apply] at h
  have h' := right_ne_zero_of_mul h
  rw [Matrix.single_apply] at h'
  split_ifs at h' with he
  · change proj a.2 = _ ∧ proj b.2 = _
    rw [← he.1, ← he.2]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl h'

end leanSphincs.QuantumGame.StaticWave.Support
