module

public import Proof.Qrpm.Multi.FixedSplit
public import Proof.Qrpm.Assembly.FixedSplitBound

@[expose] public section

/-!
# The global sector split of the keyed pruned game

**Partitions of the keyed game** (`CompatibleK`, `prunedK_partition`). A partition of the runtime
register commuting with every local instrument, direct call, signing block of every user, clear
projection of every key and terminal suffix splits the keyed pruned game exactly, at every memo.
For a registry of `h`, `k`, `k'` cells and a runtime charge vanishing only off the registry, the
registry partition is such a partition (`compatible3K`); on a substate without empty decompressed
cell the keyed game is the sum over the tables on the registry of the game on the sector cuts
(`prunedK_split3`). This is one split of the **common** database shared by all users.

**The three stages and their aggregation** (`sector_levels`). Fix `k` at the rates `R₁` first (table
`a`), `k'` at the middle rates `R₂ a` next (table `b`), `h` at the caps `R₃ a b` last (table `c`) —
for the global trial registry `R₁ = gRates`, `R₂ a = gXis (kOf a)`, `R₃ a b = gCaps`. Given the
stage splits, the stage weights `|Z|⁻¹^#R₁`, `|Z|⁻¹^#R₂`, `|X|⁻¹^#R₃` of the zero-charge entry,
the replacement of the clear family before the `h` split at a cost `ε` times the weight (for all
users, `ε = n · 2^-80` by `prunedK_clear_le`), and a sector assumption bounding the game on every
sector of a full triple satisfying `Ok`, the game is at most
`avg k, avg k', avg h, (flag ¬Ok + Gv) + ε + cr entry`. A sector failing a condition needed by
the next stage pays its full weight through `flag ¬Ok = 1` on every completion of the sector, with
no reweighting by a success probability.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm IPFunctor Private StaticWave StaticWave.Triple _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open Stopped (wires framed)
open StaticWave.Cut (retain)

/-! ## Partitions of the keyed pruned game -/

section partition

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {B C : QReg} {α β ι : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Stopped.Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))
  (parts : Cut.Partition R.D ι)

/-- **A partition compatible with the keyed pruned game.** -/
structure CompatibleK : Prop where
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) i (ρ : SubState (A × R.D)) b,
    let d := (LocalSig.Interp.instruments o).frame R.D
    d.post (parts.cut i ρ) b = parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b)
  direct : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E),
    parts.preserves (A := A) (B := QReg.of (wires ports X Z i × E))
      (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
  sign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) w,
    parts.preserves (A := A) (B := QReg.of (U × E)) (Keyed.request R v sg u m E e w)
  clear : ∀ {A : QReg} (κ : Keyed.Key n) w i (ρ : SubState (A × R.D)),
    retain (G A κ w) (parts.cut i ρ) = parts.cut i (retain (G A κ w) ρ)
  final : ∀ a, parts.preserves (A := B) (B := C) (R.run₂ .instruments (suffix a))

variable {ports R v sg suffix W G parts}

/-- **A compatible partition splits the keyed pruned game** at every memo. -/
theorem prunedK_partition (hc : CompatibleK ports R v sg suffix G parts) (hW : MeasurableSet W)
    {A : QReg} (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x t (parts.cut none ρ) =
      ∑' i, Keyed.pruned ports R v sg suffix W G x t (parts.cut (some i) ρ) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact parts.terminal _ (hc.final a) hW ρ
  | primBind A B o k ih =>
    let d := (LocalSig.Interp.instruments o).frame R.D
    let f := fun b ↦ Keyed.pruned ports R v sg suffix W G (k b) t
    change (∑' b, f b (d.post (parts.cut none ρ) b)) =
      ∑' i, ∑' b, f b (d.post (parts.cut (some i) ρ) b)
    rw [tsum_comm]
    simp_rw [show ∀ i b, d.post (parts.cut i ρ) b =
      parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b) from fun i b ↦ hc.prim o i ρ b]
    exact tsum_congr fun b ↦ ih b hc t (d.post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact parts.across (A := A) (B := QReg.of (wires ports X Z i × E)) _
        (hc.direct i E e) (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t)
        (fun r ↦ ih r hc t) ρ
    | sign u m =>
      have split (w : Word) (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) :
          (∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut none σ) r)) =
          ∑' i, ∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
            ((Keyed.request R v sg u m E e w).post (parts.cut (some i) σ) r) :=
        parts.across (A := A) (B := QReg.of (U × E)) _ (hc.sign u m E e w)
          (fun r ↦ Keyed.pruned ports R v sg suffix W G (k r) t') (fun r ↦ ih r hc t') σ
      let pay := fun (w : Word) (t' : Keyed.Memo (Keyed.Key n)) (σ : SubState (A × R.D)) ↦
        ∑' r, Keyed.pruned ports R v sg suffix W G (k r) t'
          ((Keyed.request R v sg u m E e w).post σ r)
      let next := fun σ ↦ match t (u, m) with
        | some w => pay w t σ
        | none => avg fun w ↦
            pay w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) σ)
      have he (σ : SubState (A × R.D)) : Keyed.pruned ports R v sg suffix W G
          (QuantumComp₂.queryBind (.sign u m) E e k) t σ = next σ := by
        erw [Keyed.pruned.eq_4 ports R v sg suffix W G A t σ u m E e (fun b ↦ k b.down)]
        unfold next
        cases t (u, m) <;> rfl
      refine (he _).trans (Eq.trans ?_ (tsum_congr fun i ↦ (he (parts.cut (some i) ρ)).symm))
      unfold next
      cases t (u, m) with
      | some w => exact split w t ρ
      | none =>
        dsimp only
        rw [← Cut.avg_tsum]
        simp_rw [hc.clear]
        exact avg_congr fun w ↦ split w _ _

end partition

/-! ## Registry partitions of the keyed game on `runtimeR` -/

section registry

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (B : Registry X Z)
  (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)
  {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Fin n → Stopped.Answer (tmplSpec X Z S D M good)) {C : QReg}
  {α β : Type} (suffix : α → QComp (recHwSpec X Z S M) U C β)
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × (runtimeR (X := X) (Z := Z) m₀).D))

include hκ in
/-- **The registry partition is compatible with the keyed pruned game** when the signing blocks of
all users and the suffixes charge only off the registry and the clear sets are invariant off it. -/
theorem compatible3K
    (hsign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) κ' w, Invariant B (G A κ' w)) :
    CompatibleK ports (runtimeR m₀) v sg suffix G (FixedSplit.regPartition (Finset S × M) B) where
  prim o i ρ b := SubState.ext (Sector.frame_branch_conj LocalSig.Interp.instruments o
    (D := QReg.of (HwReg X Z (Finset S × M)))
      (hwDecProj (FixedSplit.partSet3 (Finset S × M) B i)) b ρ.matrix)
  direct i E e :=
    FixedSplit.regPartition_preserves_queryStep m₀ B (i := .inl (.inl (.inl (ports i)))) trivial
      E e
  sign u m E e w := FixedSplit.regPartition_preserves_run₂ m₀ B κ hκ _ (hsign u m E e w)
  clear κ' w i ρ := retain_ecut3 _ (FixedSplit.on_partEvent3 B i) (fun _ ↦ Iff.rfl) (hG _ κ' w) ρ
  final a := FixedSplit.regPartition_preserves_run₂ m₀ B κ hκ _ (hfinal a)

include hκ in
/-- **One stage of the split of the common database.** On a substate without empty decompressed
cell, the keyed pruned game of all users is the sum, over the tables on `B`, of the game on the
registry sector cuts. -/
theorem prunedK_split3 [MeasurableSpace β] (W : Set β) (hW : MeasurableSet W)
    (hsign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w u) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A : QReg) κ' w, Invariant B (G A κ' w))
    (x : QComp (taggedSpec n (wires ports X Z)) U U α) (t : Keyed.Memo (Keyed.Key n))
    (ρ : SubState (U × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : TotalDB.DecNoBot ρ.matrix) :
    Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t ρ =
      ∑' tab : FixedSplit.RegTab B, Keyed.pruned ports (runtimeR m₀) v sg suffix W G x t
        (Sector.ecut (secSet3 (Finset S × M) B (FixedSplit.extend3 B tab)) ρ) := by
  have h := prunedK_partition (compatible3K m₀ B κ hκ ports v sg suffix G hsign hfinal hG) hW x t ρ
  have e : (FixedSplit.regPartition (Finset S × M) B).cut none ρ = ρ :=
    FixedSplit.ecut_none_of_decNoBot B hρ
  rw [e] at h
  exact h

end registry

/-! ## The three stages, aggregated over full triples -/

section levels

variable {X Z St : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Z] [DecidableEq Z]
  [Nonempty Z]
  (R₁ : Finset X) (R₂ : (↥R₁ → Z) → Finset X) (R₃ : ∀ a : ↥R₁ → Z, (↥(R₂ a) → Z) → Finset Z)

/-- The restriction of `k` to the rates. -/
def aRes (k : X → Z) : ↥R₁ → Z := fun x ↦ k x.1

/-- The restriction of `k'` to the middle rates of `a`. -/
def bRes (a : ↥R₁ → Z) (k' : X → Z) : ↥(R₂ a) → Z := fun x ↦ k' x.1

/-- The restriction of `h` to the caps of `(a, b)`. -/
def cRes (a : ↥R₁ → Z) (b : ↥(R₂ a) → Z) (h : Z → X) : ↥(R₃ a b) → X := fun z ↦ h z.1

/-- **The data of a three-stage sector split** of one game at one world: the stage cuts of the
entry, the game `V₀` with the actual clear family, the game `V₃ a b` with the clear family
restricted before the `h` split, residuals, weights, the stage conditions and the sector
assumption. -/
structure Stages where
  /-- The entry state. -/
  entry : St
  /-- The weight of a state. -/
  wt : St → ℝ≥0∞
  /-- The three cuts. -/
  cut1 : (↥R₁ → Z) → St → St
  cut2 : ∀ a : ↥R₁ → Z, (↥(R₂ a) → Z) → St → St
  cut3 : ∀ a : ↥R₁ → Z, ∀ b : ↥(R₂ a) → Z, (↥(R₃ a b) → X) → St → St
  /-- The game with the actual clear family, and its residual. -/
  V₀ : St → ℝ≥0∞
  cr₀ : St → ℝ≥0∞
  /-- The game with the restricted clear family of `(a, b)`, and its residual. -/
  V₃ : ∀ a : ↥R₁ → Z, (↥(R₂ a) → Z) → St → ℝ≥0∞
  cr₃ : ∀ a : ↥R₁ → Z, (↥(R₂ a) → Z) → St → ℝ≥0∞
  /-- The conditions of the three stages. -/
  good1 : Prop
  good2 : (↥R₁ → Z) → Prop
  good3 : ∀ a : ↥R₁ → Z, (↥(R₂ a) → Z) → Prop
  /-- The surcharge of the clear replacement. -/
  ε : ℝ≥0∞
  /-- The games are payoffs. -/
  V₀_le : ∀ σ, V₀ σ ≤ wt σ
  V₃_le : ∀ a b σ, V₃ a b σ ≤ wt σ
  entry_le : wt entry ≤ 1
  /-- The stage splits and the residual disintegrations. -/
  split1 : good1 → V₀ entry = ∑' a, V₀ (cut1 a entry)
  cr1 : good1 → ∑' a, cr₀ (cut1 a entry) ≤ cr₀ entry
  split2 : good1 → ∀ a, good2 a →
    V₀ (cut1 a entry) = ∑' b, V₀ (cut2 a b (cut1 a entry))
  cr2 : good1 → ∀ a, good2 a → ∑' b, cr₀ (cut2 a b (cut1 a entry)) ≤ cr₀ (cut1 a entry)
  clear : good1 → ∀ a, good2 a → ∀ b, good3 a b →
    V₀ (cut2 a b (cut1 a entry)) ≤ V₃ a b (cut2 a b (cut1 a entry)) +
      ε * wt (cut2 a b (cut1 a entry))
  mono : ∀ a b σ, cr₃ a b σ ≤ cr₀ σ
  split3 : good1 → ∀ a, good2 a → ∀ b, good3 a b →
    V₃ a b (cut2 a b (cut1 a entry)) = ∑' c, V₃ a b (cut3 a b c (cut2 a b (cut1 a entry)))
  cr3 : good1 → ∀ a, good2 a → ∀ b, good3 a b →
    ∑' c, cr₃ a b (cut3 a b c (cut2 a b (cut1 a entry))) ≤ cr₃ a b (cut2 a b (cut1 a entry))
  /-- The stage weights. -/
  wt1 : good1 → ∀ a, wt (cut1 a entry) ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁
  wt2 : good1 → ∀ a, good2 a → ∀ b, wt (cut2 a b (cut1 a entry)) ≤
    (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ a)
  wt3 : good1 → ∀ a, good2 a → ∀ b, good3 a b → ∀ c,
    wt (cut3 a b c (cut2 a b (cut1 a entry))) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ ^ #(R₃ a b) *
      ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ a))

variable {R₁ R₂ R₃} (st : Stages (St := St) R₁ R₂ R₃)
  (Ok : (X → Z) → (X → Z) → (Z → X) → Prop) (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)

/-- **The sector assumption**: on the sector of a full triple satisfying `Ok`, the restricted game
is at most `Gv` times the sector's upper weight plus the residual. -/
def Stages.SectorBound : Prop :=
  ∀ k k' h, Ok k k' h →
    st.V₃ (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')
        (st.cut3 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')
          (cRes R₁ R₂ R₃ (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') h)
          (st.cut2 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') (st.cut1 (aRes R₁ k) st.entry))) ≤
      Gv k k' h * ((Fintype.card X : ℝ≥0∞)⁻¹ ^ #(R₃ (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')) *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ *
          (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ (aRes R₁ k)))) +
      st.cr₃ (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')
        (st.cut3 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')
          (cRes R₁ R₂ R₃ (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') h)
          (st.cut2 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') (st.cut1 (aRes R₁ k) st.entry)))

variable {st Ok Gv}

/-- **Level III**: one `(a, b)` sector passing the third stage. -/
theorem Stages.level3 (hG : st.SectorBound Ok Gv) (k k' : X → Z) (h1 : st.good1)
    (h2 : st.good2 (aRes R₁ k)) (h3 : st.good3 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k')) :
    st.V₀ (st.cut2 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') (st.cut1 (aRes R₁ k) st.entry)) ≤
      ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ (aRes R₁ k))) *
        avg (fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε) +
      st.cr₀ (st.cut2 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') (st.cut1 (aRes R₁ k) st.entry)) := by
  set a := aRes R₁ k
  set b := bRes R₁ R₂ a k'
  set ρ := st.cut2 a b (st.cut1 a st.entry)
  set W2 : ℝ≥0∞ := (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ a)
  have hsec : ∑' c, st.V₃ a b (st.cut3 a b c ρ) ≤
      avg (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h)) + ∑' c, st.cr₃ a b (st.cut3 a b c ρ) := by
    refine FixedSplit.tsum_le_avg_add (R₃ a b) (fun c ↦ st.V₃ a b (st.cut3 a b c ρ))
      (fun c ↦ st.cr₃ a b (st.cut3 a b c ρ)) (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h))
      fun h ↦ ?_
    by_cases hok : Ok k k' h
    · refine (hG k k' h hok).trans (add_le_add ?_ le_rfl)
      rw [mul_comm (Gv k k' h), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self)
    · refine le_add_right ((st.V₃_le _ _ _).trans ((st.wt3 h1 a h2 b h3 _).trans ?_))
      rw [flag_true hok]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_right' (le_self_add : (1 : ℝ≥0∞) ≤ 1 + Gv k k' h))
  calc st.V₀ ρ ≤ st.V₃ a b ρ + st.ε * st.wt ρ := st.clear h1 a h2 b h3
    _ ≤ (avg (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h)) + st.cr₀ ρ) + st.ε * W2 := by
        refine add_le_add ?_ (mul_le_mul' le_rfl (st.wt2 h1 a h2 b))
        rw [st.split3 h1 a h2 b h3]
        exact hsec.trans (add_le_add le_rfl ((st.cr3 h1 a h2 b h3).trans (st.mono a b ρ)))
    _ = W2 * avg (fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε) + st.cr₀ ρ := by
        rw [avg_mul, avg_add (fun h ↦ flag (¬Ok k k' h) + Gv k k' h) (fun _ ↦ st.ε), avg_const]
        ring

/-- **Level II**: one `k` sector passing the second stage. -/
theorem Stages.level2 (hG : st.SectorBound Ok Gv) (k : X → Z) (h1 : st.good1)
    (h2 : st.good2 (aRes R₁ k))
    (hbad3 : ∀ k', ¬st.good3 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') → ∀ h, ¬Ok k k' h) :
    st.V₀ (st.cut1 (aRes R₁ k) st.entry) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ *
        avg (fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε) +
      st.cr₀ (st.cut1 (aRes R₁ k) st.entry) := by
  set a := aRes R₁ k
  set ρ := st.cut1 a st.entry
  rw [st.split2 h1 a h2]
  refine (FixedSplit.tsum_le_avg_add (R₂ a) (fun b ↦ st.V₀ (st.cut2 a b ρ))
    (fun b ↦ st.cr₀ (st.cut2 a b ρ))
    (fun k' ↦ (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ *
      avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε) fun k' ↦ ?_).trans ?_
  · by_cases h3 : st.good3 a (bRes R₁ R₂ a k')
    · refine (Stages.level3 hG k k' h1 h2 h3).trans (add_le_add (le_of_eq ?_) le_rfl)
      ring
    · refine le_add_right ((st.V₀_le _).trans ((st.wt2 h1 a h2 _).trans ?_))
      have h1' : 1 ≤ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε :=
        FixedSplit.one_le_avg_of_bad _ fun h ↦ FixedSplit.one_le_flag_add (hbad3 k' h3 h) _ _
      calc (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ a) =
            (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(R₂ a) * ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #R₁ * 1) := by
            ring
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h1')
  · rw [avg_mul]
    exact add_le_add le_rfl (st.cr2 h1 a h2)

/-- **The aggregated three-stage bound.** -/
theorem Stages.le_avg (hG : st.SectorBound Ok Gv) (hbad1 : ¬st.good1 → ∀ k k' h, ¬Ok k k' h)
    (hbad2 : ∀ k, ¬st.good2 (aRes R₁ k) → ∀ k' h, ¬Ok k k' h)
    (hbad3 : ∀ k k', ¬st.good3 (aRes R₁ k) (bRes R₁ R₂ (aRes R₁ k) k') → ∀ h, ¬Ok k k' h) :
    st.V₀ st.entry ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h) + st.ε +
        st.cr₀ st.entry := by
  by_cases h1 : st.good1
  · rw [← FixedSplit.avg3_add_const]
    rw [st.split1 h1]
    refine (FixedSplit.tsum_le_avg_add R₁ (fun a ↦ st.V₀ (st.cut1 a st.entry))
      (fun a ↦ st.cr₀ (st.cut1 a st.entry))
      (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + st.ε) fun k ↦ ?_).trans
      (add_le_add le_rfl (st.cr1 h1))
    by_cases h2 : st.good2 (aRes R₁ k)
    · exact Stages.level2 hG k h1 h2 (hbad3 k)
    · refine le_add_right ((st.V₀_le _).trans ((st.wt1 h1 _).trans ?_))
      exact le_mul_of_one_le_right' (FixedSplit.one_le_avg_of_bad _ fun k' ↦
        FixedSplit.one_le_avg_of_bad _ fun h ↦ FixedSplit.one_le_flag_add (hbad2 k h2 k' h) _ _)
  · refine le_add_right (le_add_right ((st.V₀_le _).trans (st.entry_le.trans ?_)))
    exact FixedSplit.one_le_avg_of_bad _ fun k ↦ FixedSplit.one_le_avg_of_bad _ fun k' ↦
      FixedSplit.one_le_avg_of_bad _ fun h ↦ by
        rw [flag_true (hbad1 h1 k k' h)]
        exact le_self_add

end levels

end leanSphincs.QuantumGame.Multi.Qrpm
