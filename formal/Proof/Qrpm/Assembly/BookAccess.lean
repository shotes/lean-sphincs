module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.BookKeep
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# Local operations and direct calls on the QRPM book

On the comparison runtime `runtimeR m₀` (any `m₀`), the book `account π p P T y f t`:

* `State.of_keepsD`: the state survives every step keeping all decompressed supports (the safe
  hardware reads only the hardwired register).
* `valid_prim`, `valid_direct`: validity survives a framed local instrument and a sponge call (one
  query of the budget, one unit of grade).
* `prim_rule`, `oracle_rule`: the `prim` and `oracle` fields of `Cut.AwardRules` (and of
  `Cut.Rules`); the bank is the shadow ledger, charged at a sponge call by
  `predicted_access_bad_grade72`.
* `valid_primAt`, `valid_directAt`, `ValidAt.step`, `ValidAt.weaken`, `ValidAt.grade`: the same for
  `ValidAt` under any grade ceiling, paying each unit of grade from the physical room.
* `bookRWith`, `prim_ruleWith`, `oracle_ruleWith`: the rules for every `accountWith`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {A B : QReg}

/-- **The state survives every step keeping all decompressed supports.** -/
theorem State.of_keepsD {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} {σ : SubState (B × Store p M)}
    (h : State π p P T y f t bs L ρ) (hk : KeepsD p ρ σ) : State π p P T y f t bs L σ :=
  ⟨supp_hw_of_keepsD hk (fun s s' e hs ↦
      show Deploy.SafeW π p P T y f bs s'.2.1 from e ▸ (show Deploy.SafeW π p P T y f bs s.2.1 from hs))
      h.safe,
    hk _ h.total, inv3_of_keepsD hk _ _ h.fixed, hk _ h.reads⟩

variable (m₀ : Finset (@Joint.Coord p.params) × M)

/-- **Validity survives a framed local instrument**, under every ceiling and physical room. -/
theorem valid_primAt (o : LocalSig.instruments.{0}.Op A) {C c : ℕ} {j : @Journal p.params}
    {l : Log} {mo : Cut.Memo} {s : ℕ} {ρ : SubState (A × Store p M)}
    (h : ValidAt π p P T y f t C c j l mo s ρ) (b : LocalSig.instruments.Outcome o) :
    ValidAt π p P T y f t (A := LocalSig.instruments.next o b) C c j l mo s
      (((LocalSig.Interp.instruments o).frame (QReg.of (Store p M))).post ρ b) := by
  obtain ⟨fits, L, saved, ⟨pages, n, hn, hg⟩, st⟩ := h
  exact ⟨fits, L, saved, ⟨pages, n, hn, graded_prim π p P T y f o b hg⟩,
    st.of_keepsD (keepsD_prim p o ρ b)⟩

/-- **Validity survives a framed local instrument.** -/
theorem valid_prim (o : LocalSig.instruments.{0}.Op A) {j : @Journal p.params} {l : Log}
    {mo : Cut.Memo} {q s : ℕ} {ρ : SubState (A × Store p M)}
    (h : Valid π p P T y f t j l mo q s ρ) (b : LocalSig.instruments.Outcome o) :
    Valid π p P T y f t (A := LocalSig.instruments.next o b) j l mo q s
      (((LocalSig.Interp.instruments o).frame (QReg.of (Store p M))).post ρ b) :=
  valid_primAt o h b

/-- **Validity survives any step keeping the decompressed supports and raising the grade by at
most `δ`**, which it pays from the physical room. -/
theorem ValidAt.step {C c δ : ℕ} {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {s : ℕ}
    {ρ : SubState (A × Store p M)} {σ : SubState (B × Store p M)}
    (h : ValidAt π p P T y f t C (c + δ) j l mo s ρ) (hk : KeepsD p ρ σ)
    (hg : ∀ n, Trial.Graded π p (material p P T) y f n ρ →
      Trial.Graded π p (material p P T) y f (n + δ) σ) :
    ValidAt π p P T y f t C c j l mo s σ := by
  obtain ⟨fits, L, saved, ⟨pages, n, hn, hgn⟩, st⟩ := h
  exact ⟨fits, L, saved, ⟨pages, n + δ, by omega, hg n hgn⟩, st.of_keepsD hk⟩

/-- Less physical room is still room. -/
theorem ValidAt.weaken {C c c' : ℕ} {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {s : ℕ}
    {ρ : SubState (A × Store p M)} (h : ValidAt π p P T y f t C c j l mo s ρ) (hc : c' ≤ c) :
    ValidAt π p P T y f t C c' j l mo s ρ := by
  obtain ⟨fits, L, saved, room, st⟩ := h
  exact ⟨fits, L, saved, room.mono (by omega), st⟩

/-- **Validity survives a sponge call**, with one physical call of the room. -/
theorem valid_directAt (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E) {C c : ℕ}
    {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {s : ℕ} {ρ : SubState (A × Store p M)}
    (h : ValidAt π p P T y f t C (c + 1) j l mo s ρ) :
    ValidAt π p P T y f t (A := QReg.of (spongeIn X Z i × E)) C c j l mo s
      (Cut.accessed m₀ i E e ρ) :=
  h.step (keepsD_sponge p m₀ i E e ρ) fun _ hg ↦ graded_sponge π p P T y f m₀ i E e hg

/-- **Validity survives a sponge call**, with one query of the budget. -/
theorem valid_direct (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E)
    {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {q s : ℕ} {ρ : SubState (A × Store p M)}
    (hq : 1 ≤ q) (h : Valid π p P T y f t j l mo q s ρ) :
    Valid π p P T y f t (A := QReg.of (spongeIn X Z i × E)) j l mo (q - 1) s
      (Cut.accessed m₀ i E e ρ) :=
  valid_directAt m₀ i E e (by rwa [Nat.sub_add_cancel hq])

/-- The grade of a valid state is at most its ceiling. -/
theorem ValidAt.grade {C c : ℕ} {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {s : ℕ}
    {ρ : SubState (A × Store p M)} (h : ValidAt π p P T y f t C c j l mo s ρ) :
    letI := p.params
    QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2) (Set.Iic C) ρ.matrix := by
  obtain ⟨-, L, -, ⟨-, n, hn, hg⟩, -⟩ := h
  exact Trial.graded_mono π p (material p P T) y f (by omega) hg

/-- The grade of a valid state is at most `2^72`. -/
theorem Valid.grade72 {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {q s : ℕ}
    {ρ : SubState (A × Store p M)} (h : Valid π p P T y f t j l mo q s ρ) :
    letI := p.params
    QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2) (Set.Iic (2^72)) ρ.matrix :=
  ValidAt.grade h

variable (π p P T y f t)

variable (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

/-- `accountWith` over the register `(oracle p m) .D` of the runtime (the same carrier as
`Store p M`), as `Cut.IssueRule` and `Cut.AwardRules` require. -/
noncomputable def bookRWith (m : M) : Cut.Account (oracle (M := M) p m).D (@Journal p.params) where
  valid h l mo q s ρ := (accountWith (M := M) π p P T y f t B price v C room).valid h l mo q s ρ
  bank h s ρ := (accountWith (M := M) π p P T y f t B price v C room).bank h s ρ
  rate := (accountWith (M := M) π p P T y f t B price v C room).rate
  verify := v
  fixed := (accountWith (M := M) π p P T y f t B price v C room).fixed
  step := (accountWith (M := M) π p P T y f t B price v C room).step

/-- **The `prim` field** of `Cut.AwardRules` (and `Cut.Rules`) for every `accountWith`. -/
theorem prim_ruleWith : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l mo q s
    (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)),
    (accountWith (M := M) π p P T y f t B price v C room).valid h l mo q s ρ →
    let d := (LocalSig.Interp.instruments o).frame (runtimeR (X := X) (Z := Z) m₀).D
    (∀ b, (accountWith (M := M) π p P T y f t B price v C room).valid
      (A := LocalSig.instruments.next o b) h l mo q s (d.post ρ b)) ∧
    (∑' b, (accountWith (M := M) π p P T y f t B price v C room).bank
      (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤
      (accountWith (M := M) π p P T y f t B price v C room).bank h s ρ := by
  intro A o h l mo q s ρ hv d
  exact ⟨fun b ↦ valid_primAt o hv b, Cut.predicted_frame _ _ _ ρ o⟩

/-- **The `oracle` field** of `Cut.AwardRules` for every `accountWith` whose room pays one unit
per query and whose bank is charged by `price` at a sponge call under the ceiling. -/
theorem oracle_ruleWith (hroom : ∀ q, 1 ≤ q → room (q - 1) + 1 ≤ room q)
    (hacc : ∀ {A : QReg} (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E)
      (j : @Journal p.params) (s : ℕ) (ρ : SubState (A × Store p M)),
      (letI := p.params;
        QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2) (Set.Iic C) ρ.matrix) →
      Cut.predicted (A := QReg.of (spongeIn X Z i × E)) (B j) (letI := p.params; j.seen) s
          (Cut.accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
        Cut.predicted (B j) (letI := p.params; j.seen) s ρ ^ (2⁻¹ : ℝ) +
          (Cut.forecast price (letI := p.params; j.seen) s * Cut.wt ρ) ^ (2⁻¹ : ℝ))
    {I : Type} (ports : I → SpongePort) :
    ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E) h l mo q s
    (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)), 1 ≤ q →
    (accountWith (M := M) π p P T y f t B price v C room).valid h l mo q s ρ →
    let σ := ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl (ports i)))) E e).post
      ρ ()
    (accountWith (M := M) π p P T y f t B price v C room).valid
      (A := QReg.of (wires ports X Z i × E)) h l mo (q-1) s σ ∧
    (accountWith (M := M) π p P T y f t B price v C room).bank
      (A := QReg.of (wires ports X Z i × E)) h s σ ^ (2⁻¹ : ℝ) ≤
      (accountWith (M := M) π p P T y f t B price v C room).bank h s ρ ^ (2⁻¹ : ℝ) +
        ((accountWith (M := M) π p P T y f t B price v C room).rate h s * Cut.wt ρ) ^
          (2⁻¹ : ℝ) := by
  intro A i E e h l mo q s ρ hq hv σ
  have hv' : ValidAt π p P T y f t C (room (q - 1) + 1) h l mo s ρ :=
    ValidAt.weaken (show ValidAt π p P T y f t C (room q) h l mo s ρ from hv) (hroom q hq)
  exact ⟨valid_directAt m₀ (ports i) E e hv', hacc (ports i) E e h s ρ hv.grade⟩

/-- **The `prim` field** of `Cut.AwardRules` for the book. -/
theorem prim_rule : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l mo q s
    (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)),
    (account (M := M) π p P T y f t).valid h l mo q s ρ →
    let d := (LocalSig.Interp.instruments o).frame (runtimeR (X := X) (Z := Z) m₀).D
    (∀ b, (account (M := M) π p P T y f t).valid (A := LocalSig.instruments.next o b) h l mo q s
      (d.post ρ b)) ∧
    (∑' b, (account (M := M) π p P T y f t).bank (A := LocalSig.instruments.next o b) h s
      (d.post ρ b)) ≤ (account (M := M) π p P T y f t).bank h s ρ := by
  intro A o h l mo q s ρ hv d
  exact ⟨fun b ↦ valid_prim o hv b, Cut.predicted_frame _ _ _ ρ o⟩

/-- **The `oracle` field** of `Cut.AwardRules` for the book, in a prepared world. -/
theorem oracle_rule (hp : Prepared π p P T y f t) {I : Type} (ports : I → SpongePort) :
    ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E) h l mo q s
    (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)), 1 ≤ q →
    (account (M := M) π p P T y f t).valid h l mo q s ρ →
    let σ := ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl (ports i)))) E e).post
      ρ ()
    (account (M := M) π p P T y f t).valid (A := QReg.of (wires ports X Z i × E)) h l mo (q-1) s
      σ ∧
    (account (M := M) π p P T y f t).bank (A := QReg.of (wires ports X Z i × E)) h s σ ^
      (2⁻¹ : ℝ) ≤ (account (M := M) π p P T y f t).bank h s ρ ^ (2⁻¹ : ℝ) +
        ((account (M := M) π p P T y f t).rate h s * Cut.wt ρ) ^ (2⁻¹ : ℝ) := by
  intro A i E e h l mo q s ρ hq hv σ
  exact ⟨valid_direct m₀ (ports i) E e hq hv,
    predicted_access_bad_grade72 hp.perm m₀ (ports i) E e ρ _ s hv.grade⟩

end leanSphincs.QuantumGame.Qrpm.Book
