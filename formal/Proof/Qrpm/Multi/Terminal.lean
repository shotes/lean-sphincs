module

public import Proof.Qrpm.Multi.Leaf
public import Proof.Qrpm.Multi.BookBase
public import Proof.Qrpm.Multi.GuardOff
public import Proof.Qrpm.Multi.SkeletonStart
public import Proof.Qrpm.Assembly.JudgeCreditBound
public import Proof.Qrpm.Assembly.JudgeBookSupp
public import Proof.Qrpm.Assembly.RoomGrade

@[expose] public section

/-!
# The terminal rule of the joint book

The judge of the selected user (`judgeₙ`) is paid once against the **joint** short event `B7` of
all journals at their disclosures, off the global contact:

* `paidₙ`: the winning weight of `judgeₙ` on `o` off `contactₙ`;
* `paidₙ_le_of`: for any terminal event `B` with upward closed slices and the fresh bound `ε` below
  `N + 1` entries, from grade at most `t`, `t + 3 · 920 ≤ N`, the held leaves give
  `√paidₙ ≤ reserve (mass B ρ) (6 ε wt) wt 2¹² 2⁻⁴²` (`JudgeCreditBound`, the scalar fresh port
  bound and the keep corrections; the verifier makes `3 · 920` memory-keeping reads);
* `startₙ_eq`: the global start register is the start hardware `startHwJ` of the whole forest;
* `freshBound_bookBad7ₙ`: every slice of `bookBad7ₙ` at the start hardware has the fresh rate
  `u + topPrice d + 2^-168` below `2^155 + 3 · 920 + 1` entries (owners unique at injective words,
  the frozen forest of at most `2^105` rows per table);
* `supp_of_stateJ`: the decompressed support of the common book state;
* `paidₙ_le_bookₙ`: **the terminal rule**: on a valid joint book state (either forecast), the paid
  part of the judge is at most the book's bound with no layer left,
  `√bank + 4096 √(rate wt) + (2^-42 + r fSign) √wt`. The verifier credit `4096 √rate + 2^-42` is
  consumed **once**, for the one selected user; no union over users or targets.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Matrix leanSphincs.QuantumBridge leanSphincs.Security
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Paths
  leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning leanSphincs.QuantumGame.Qrpm.Judge
  Pages StaticWave.Cut
open Qrom.Assembly.JudgeLeaf (LeafGoodD)
open Qrom.Assembly.Trial (Supp DSupp)
open _root_.Quantum.Xmss.Assembly (recSpec runtimeR)
open Spec Private
open scoped ENNReal Kronecker Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n)

/-- **The paid effect of the joint judge**: the winning weight of the selected user's verifier on
`o` off the global contact. -/
noncomputable def paidₙ (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (o : Multi.Output n)
    (ρ : SubState (U × @Storeₙ p.params M n)) : ℝ≥0∞ :=
  ∑' r, wt (retain {x | x.2 ∉ contactₙ π p A w}
    (((runtimeR m₀).run₂ .instruments (judgeₙ (M := M) π p A w o)).post ρ r)) *
      Shared.Won.indicator 1 r

/-- **The joint judge's paid part against a terminal event** `B` with upward closed slices and the
fresh bound `ε` below `N + 1` entries, from grade at most `t`, `t + 3 · 920 ≤ N`. -/
theorem paidₙ_le_of (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (o : Multi.Output n)
    (B : Set (@Storeₙ p.params M n)) (hup : ∀ W m, UpClosed (slice B W m)) {N t : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (htN : t + 3 * 920 ≤ N) (Inv : Hw X Z × (Finset (@Coord p.params n) × (Fin n → M)) → Prop)
    (I : @Storeₙ p.params M n → Prop)
    (hx : Held (T := recSpec (@Coord p.params n) (Fin n → M))
      (LeafGoodD (B ∪ contactₙ π p A w) Inv I Shared.Won 920 920 920)
      (judgeₙ (M := M) π p A w o) [])
    (ρ : SubState (U × @Storeₙ p.params M n))
    (hs : QuerySupportedOn (fun m : U × @Storeₙ p.params M n ↦ m.2)
      {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Coord p.params n) × (Fin n → M))) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × @Storeₙ p.params M n ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    paidₙ π p A w m₀ o ρ ^ (2⁻¹ : ℝ) ≤ reserve (mass B ρ) (6 * ε * wt ρ) (wt ρ) (2 ^ 12)
      ((2 ^ 42)⁻¹) := by
  let := p.params
  have h := runtimeR_credit B (contactₙ π p A w) hup hεtop hε Inv I (W := Shared.Won) m₀ _ hx
    (judgeₙ_calls (M := M) π p A w o) (judgeₙ_nonKeep (M := M) π p A w o) htN ρ hs hg
  have hk : keepCost X Z ε = ε + (2 / (Fintype.card X : ℝ≥0∞) + 2 / (Fintype.card Z : ℝ≥0∞)) := by
    unfold keepCost
    ring
  rw [hk] at h
  exact closeG (3 * 920) _ two_mul_half42 calls_le keccak_small_a keccak_small_c h

variable {π p A w}

/-- **The global start register is the start hardware of the whole forest.** -/
theorem startₙ_eq (t : SpongeKeys X Z)
    (hi : Function.Injective (Pages.capJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w))) :
    startₙ π p A w t =
      @startHwJ p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π (@fs p.params n w) t := by
  unfold startₙ startHwJ
  rw [frozenJ_eq_fullJ π p A _ _ _ hi]

/-- **The fresh bound of the joint terminal event**: at the start hardware of the forest, injective
words and a usable world, every slice of `bookBad7ₙ` has the rate `u + topPrice d + 2^-168` below
`2^155 + 3 · 920 + 1` entries. -/
theorem freshBound_bookBad7ₙ (hA : Function.Injective A) (hn : n ≤ 2 ^ 40) (i : Fin n)
    {t : SpongeKeys X Z}
    (hU : UsableAll π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) t)
    (j : Fin n → @StaticWave.Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (W : Hw X Z)
    (m : Finset (@Coord p.params n) × (Fin n → M)) :
    letI := p.params
    FreshBound (slice (bookBad7ₙ (M := Finset (Coord n) × (Fin n → M)) π p A (table w) (ys w)
        (startHwJ (mats p A (table w)) (ys w) π (fs w) t) t j d) W m) (2 ^ 155 + 3 * 920 + 1)
      (shortHₙ d + (2 ^ 168 : ℝ≥0∞)⁻¹) := by
  let := p.params
  obtain ⟨h, k, k'⟩ := t
  exact freshBound_slice_shadow7ₙ_ceil (hU.user i).perm (hU.sparseLines i)
    (ownerUnique_strAt_covAt p A (table w) (ys w) hA _ _)
    (dbGrade_startJ_profile p hn _ _ π _ k k' h) (by norm_num) W m

omit [Fintype M] [DecidableEq M] in
/-- **The decompressed support of the common book state**: no empty cell, the shared hardware
safe for every user's installed batches, and the leaf invariant `leafIₙ`. -/
theorem supp_of_stateJ (t : SpongeKeys X Z) {bs : Fin n → List (@StaticWave.GraphSigner.Batch p.params)}
    {L : List Trial.Call} [Fintype M] [DecidableEq M] {ρ : SubState (U × @Storeₙ p.params M n)}
    (hst : StateJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) t
      (@gReg p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π t) bs L ρ) :
    QuerySupportedOn (fun m : U × @Storeₙ p.params M n ↦ m.2)
      {s | NoBotDb s.1 ∧
        (SafeJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) bs s.2.1 ∧
          (SafeJ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) bs s.2.1 ∧
            StaticWave.Triple.SecEvent3
              (@gReg p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π t) t s.1 ∧
            s ∈ Trial.PageD π L))}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Coord p.params n) × (Fin n → M))) ρ.matrix) := by
  let := p.params
  have hdec : ∀ G : Set (@Storeₙ p.params M n), DSupp G ρ.matrix →
      QuerySupportedOn (fun m : U × @Storeₙ p.params M n ↦ m.2) G
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
          compressReg X Z (Finset (Coord n) × (Fin n → M))) ρ.matrix) := by
    intro G h
    unfold DSupp Supp Qrom.Assembly.Trial.dec at h
    rwa [MatrixMap.amplifyLeft_conj] at h
  have h1 := hdec _ hst.total
  have h2 := Book.dsupp_snd (fun Wm ↦ SafeJ π p A (table w) (ys w) (fs w) bs Wm.1) hst.safe
  have h3 := Book.dsupp_decProj _ hst.fixed.1
  have h5 := hdec _ hst.reads
  exact (Book.supp_inter h1 (Book.supp_inter h2 (Book.supp_inter h3 h5))).mono
    fun s hs ↦ ⟨hs.1, hs.2.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- **The terminal rule of the joint book.** On a jointly usable world with injective words, an
enabled global layer and `n ≤ 2^40`, at a valid state of the joint book (any forecast `Tp`, with
the start hardware of the forest and the global registry) whose tagged log is the output's, the
paid part of the selected user's judge is at most the book's bound with no layer left. -/
theorem paidₙ_le_bookₙ (hA : Function.Injective A) (hn : n ≤ 2 ^ 40) {t : SpongeKeys X Z}
    (hU : UsableAll π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w) t)
    (he : enabledₙ π p A w) {Q : Type} {Tp : Tapes n (@ForsPrice.View p.params)}
    {res : (Q → ℕ) → Tp.Res} {P : ℕ} (m₀ : Finset (@Coord p.params n) × (Fin n → M))
    (o : Multi.Output n) (c : ℝ≥0∞) {j : Fin n → @StaticWave.Journal p.params}
    {mo : Keyed.Memo (Keyed.Key n)} {h r : ℕ} {cap : Q → ℕ}
    {ρ : SubState (U × @Storeₙ p.params M n)}
    (eligible : Tp.Eligible (res cap) o.1.1)
    (hv : (bookₙ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w)
      (@startHwJ p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π
        (@fs p.params n w) t) t
      (@gReg p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π t) P Tp res).valid
        j (o.2, mo) h r cap ρ) :
    paidₙ π p A w m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      (bookₙ π p A (@table p.params n w) (@ys p.params n w) (@fs p.params n w)
        (@startHwJ p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π
          (@fs p.params n w) t) t
        (@gReg p.params n (mats p A (@table p.params n w)) (@ys p.params n w) π t) P Tp res).bound
        c j 0 r cap ρ := by
  let := p.params
  obtain ⟨hfit, L, hsaved, hroom, hst⟩ := hv
  have hi := hU.capJ_injective
  -- Verification reads one user's log. Nothing is required of a retired coordinate.
  let d : Fin n → Multiset ForsPrice.View := fun i ↦ if i = o.1.1 then (j i).seen else 0
  have hd : ∀ e, (∀ i, Tp.Eligible (res cap) i → Shared.seenₙ j i ≤ e i) → d ≤ e := by
    intro e covered i
    dsimp only [d]
    split
    · subst i; exact covered _ eligible
    · exact Multiset.zero_le _
  have hx := leaf_heldₙ (M := M) π p A w t hU he (fun i ↦ hU.apart i) o d
    (ite_eq_left rfl) hfit hsaved
  rw [startₙ_eq t hi] at hx
  obtain ⟨mg, hmg, hgr⟩ := hroom.space
  have hg : QuerySupportedOn (fun m : U × Storeₙ M n ↦ dbGrade m.2.1) (Set.Iic (2 ^ 155))
      ρ.matrix :=
    (Room.supported_live _ _ _ hgr).mono fun _ hm ↦ Set.mem_Iic.2 ((Set.mem_Iic.1 hm).trans (by omega))
  have hpaid := paidₙ_le_of π p A w m₀ o _ (fun W m ↦ upClosed_slice_shadow7ₙ W m)
    (N := 2 ^ 155 + 3 * 920) (ENNReal.add_ne_top.2 ⟨shortHₙ_ne_top _, by simp⟩)
    (fun W m ↦ freshBound_bookBad7ₙ hA hn o.1.1 hU j d W m) le_rfl _ _ hx ρ
    (supp_of_stateJ t hst) hg
  refine hpaid.trans ?_
  rw [bookₙ_bound]
  refine reserve_mono ((evₙ_eq j d ρ).symm.le.trans (mass_le_bookₙ_bank (f := fs w) (B := gReg (mats p A (table w)) (ys w) π t) (P := P)
      (Tp := Tp) (res := res) j cap ρ d hd)) ?_ le_rfl
    (by norm_num) le_self_add
  rw [← price6ₙ_eq]
  exact mul_le_mul_left (price6ₙ_le_bookₙ_rate (M := M) (π := π) (A := A) (T := table w) (y := ys w)
    (f := fs w) (F := startHwJ (mats p A (table w)) (ys w) π (fs w) t) (t := t)
    (B := gReg (mats p A (table w)) (ys w) π t) (P := P) (Tp := Tp) (res := res) j cap d hd) _

end leanSphincs.QuantumGame.Multi.Qrpm

end
