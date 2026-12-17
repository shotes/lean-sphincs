module

public import Proof.Qrpm.Assembly.EventFresh
public import Proof.Quantum.Classification.Event
public import Proof.Quantum.Read.Sqrt
public import Proof.Quantum.Sponge.KeccakBytes

@[expose] public section

/-!
# The QRPM event from C1's verifier witnesses, and the verifier's reads

**Coverage from C1, with strong freshness kept.** C1's fresh canonical case
(`QuantumClassification.FreshCanonical`) holds for a message/randomizer pair that **no signature of
the transcript used** (`¬ PairSigned`), whose digest input the verifier queried, and whose full digest
view is covered by the transcript's disclosed leaves (or which queries a hidden FORS secret). Freshness
is of the pair, not of the message: a different signature on a signed message with a fresh randomizer
is still charged.

* `pairTail par root signed t`: `t` is the block list of the digest input of a pair that `signed` does
  not exempt. With `signed := PairSigned transcript` every fresh pair's tail is a coverage tail
  (`pairTail_of_not_signed`, `pairTail_of_freshCanonical`).
* `DominatedBy S d`: every disclosed leaf of `S` sits at a landed index and is disclosed, at the same
  kept index, by a kept view of the stream `d`. A covered full view is then landed and covered by `d`
  (`landed_coverAll_of_covered`), so a covered rate is a covered rate of `covOut d`
  (`covOut_of_covered`), priced at `price d` with landing counted once.
* `dominatedBy_disclosed`: the transcript's disclosures are dominated by any stream holding the kept
  view of every signed digest, which lands.
* `mem_qrpmBad_of_freshCanonical`: C1's covered fresh case, with the verifier's digest tail held in
  the union of hardwired and database cells and reaching the rate whose view is the verification
  digest's, is in `qrpmBad`.

**The verifier's reads** (`rpow_inv_two_eventWeight_qrpmReads_le`): Read's
`rpow_inv_two_eventWeight_keepReads_le` on `qrpmBad`, at the same fresh rate as the adversary's calls
(`qrpmRate`, without `√6`): `n` reads that keep the memory give
`√w ≤ n √(ε tr ρ) + √(w ρ + n (ε + 2/2^1088 + 2/2^512) tr ρ)` (`keepCost_keccak_eq`). The classical
verifier makes at most `920` permutation calls, `3` reads each in the sponge view (`verifierReads`).
-/

open Finset
open scoped ENNReal Kronecker ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Event

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open _root_.Quantum.Qrom (Bits)

variable [Params]

/-! ## Coverage dominated by a stream of kept views -/

section cover

open Concrete Lifetime

/-- Every disclosed leaf sits at a landed index and is disclosed, at the same kept index, by a kept
view of the stream `d`. -/
def DominatedBy (S : Disclosures) (d : Multiset Security.ForsPrice.View) : Prop :=
  ∀ i κ l, l ∈ S i κ → Landed i ∧
    ∃ v ∈ d, v.1 = (localFullView (i, fun _ ↦ l)).1 ∧ v.2 κ = l

/-- **A covered full view lands and is covered by the stream.** -/
theorem landed_coverAll_of_covered {S : Disclosures} {d : Multiset Security.ForsPrice.View}
    (hS : DominatedBy S d) {view : FullDigestView} (h : Covered S view) :
    Landed view.1 ∧ Security.ForsPrice.CoverAll (localFullView view) d := by
  refine ⟨(hS view.1 ⟨0, Params.forsTrees_pos⟩ _ (h ⟨0, Params.forsTrees_pos⟩)).1, fun κ ↦ ?_⟩
  obtain ⟨-, v, hv, h1, h2⟩ := hS view.1 κ _ (h κ)
  exact ⟨v, hv, h1, h2⟩

/-- **A rate with a covered view is a covered rate** of `covOut d`. -/
theorem covOut_of_covered {S : Disclosures} {d : Multiset Security.ForsPrice.View}
    (hS : DominatedBy S d) {x : KeccakRate}
    (h : Covered S (leanSphincs.Quantum.Fibers.rateView x)) : covOut d x = true :=
  (covOut_eq_true_iff d x).2 (landed_coverAll_of_covered hS h)

open Security Security.SignatureWitness Security.QuantumClassification in
/-- **The transcript's disclosures are dominated** by a stream holding the kept view of every
signed digest, which lands. -/
theorem dominatedBy_disclosed [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (transcript : Transcript) (d : Multiset Security.ForsPrice.View)
    (h : ∀ entry ∈ transcript, ∀ signature, entry.2 = some signature →
      Landed (index f pk entry.1 signature) ∧
        localFullView (fullDigestView (verificationDigest f pk entry.1 signature)) ∈ d) :
    DominatedBy (disclosed f pk transcript) d := by
  intro i κ l hl
  classical
  simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨entry, he, signature, hs, rfl, rfl⟩ := hl
  obtain ⟨hland, hd⟩ := h entry he signature hs
  exact ⟨hland, _, hd, rfl, rfl⟩

end cover

/-! ## Fresh pairs -/

section fresh

open Concrete

/-- `t` is the block list of the digest input of a pair that `signed` does not exempt. -/
noncomputable def pairTail (parameter : PublicParameter) (root : Digest)
    (signed : Message → Randomness → Prop) (t : List KeccakRate) : Bool :=
  open scoped Classical in
  decide (∃ message randomness, t = QuantumBridge.blocks
    (messageDigestInput parameter root message randomness) ∧ ¬signed message randomness)

open scoped Classical in
theorem pairTail_eq_true_iff {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} {t : List KeccakRate} :
    pairTail parameter root signed t = true ↔ ∃ message randomness, t = QuantumBridge.blocks
      (messageDigestInput parameter root message randomness) ∧ ¬signed message randomness := by
  unfold pairTail
  exact decide_eq_true_iff

/-- **A fresh pair's digest tail is a coverage tail.** -/
theorem pairTail_of_not_signed {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} {message : Message} {randomness : Randomness}
    (h : ¬signed message randomness) :
    pairTail parameter root signed
      (QuantumBridge.blocks (messageDigestInput parameter root message randomness)) = true :=
  pairTail_eq_true_iff.2 ⟨message, randomness, rfl, h⟩

open Security Security.SignatureWitness Security.QuantumClassification in
/-- C1's fresh canonical case: the pair is not signed by the transcript, and its full digest view is
covered by the transcript's disclosures or a hidden FORS secret is queried. -/
theorem freshCanonical_cases [ShakeTable] {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {seed : MasterSeed} {transcript : Transcript} {message : Message} {signature : Signature}
    (h : FreshCanonical f pk seed transcript message signature) :
    ¬PairSigned transcript message signature.randomness ∧
      (Covered (disclosed f pk transcript)
          (fullDigestView (verificationDigest f pk message signature)) ∨
        Fors.HiddenSecretQuery f pk.parameter seed (disclosed f pk transcript)
          (trace f pk message signature)) :=
  ⟨h.2.1, h.2.2.2⟩

open Security Security.QuantumClassification in
/-- **Strong freshness is kept**: in C1's fresh case the forgery's digest tail is a coverage tail for
the pair exemption `PairSigned transcript` (exact pairs, not messages). -/
theorem pairTail_of_freshCanonical [ShakeTable] {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {seed : MasterSeed} {transcript : Transcript} {message : Message} {signature : Signature}
    (h : FreshCanonical f pk seed transcript message signature) :
    pairTail pk.parameter pk.root (PairSigned transcript)
      (QuantumBridge.blocks
        (messageDigestInput pk.parameter pk.root message signature.randomness)) = true :=
  pairTail_of_not_signed (freshCanonical_cases h).1

variable {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {N : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **A covered digest tail of the union is in the event**, the coverage read through a dominated
disclosure set. -/
theorem mem_qrpmBad_of_covered {S : Disclosures} (hS : DominatedBy S d)
    {D : DbReg KeccakRate KeccakCapacity} {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hN : dbGrade W ≤ N) {t : List KeccakRate} (ht : covTail W m t = true) {x : KeccakRate}
    (hr : Reaches π (union W D) id t x) (hc : Covered S (leanSphincs.Quantum.Fibers.rateView x)) :
    (D, W, m) ∈ qrpmBad π N structTgt covTail d :=
  mem_qrpmBad_of_cov hN ht hr (landed_coverAll_of_covered hS hc)

open Security Security.QuantumClassification in
/-- **C1's covered fresh case is in the QRPM event.** The forgery's pair is not signed by the
transcript and its view is covered by the transcript's disclosures, dominated by the stream `d`;
the coverage tails include the fresh pairs' tails; the verifier's digest tail is held in the union
and reaches the rate whose view is the verification digest's. -/
theorem mem_qrpmBad_of_freshCanonical [ShakeTable] {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {transcript : Transcript} {message : Message} {signature : Signature}
    (hfresh : ¬PairSigned transcript message signature.randomness)
    (hcov : Covered (disclosed f pk transcript)
      (fullDigestView (verificationDigest f pk message signature)))
    (hS : DominatedBy (disclosed f pk transcript) d)
    {D : DbReg KeccakRate KeccakCapacity} {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hN : dbGrade W ≤ N)
    (htail : ∀ t, pairTail pk.parameter pk.root (PairSigned transcript) t = true →
      covTail W m t = true)
    {x : KeccakRate}
    (hr : Reaches π (union W D) id
      (QuantumBridge.blocks (messageDigestInput pk.parameter pk.root message signature.randomness))
      x)
    (hx : leanSphincs.Quantum.Fibers.rateView x =
      fullDigestView (verificationDigest f pk message signature)) :
    (D, W, m) ∈ qrpmBad π N structTgt covTail d :=
  mem_qrpmBad_of_covered hS hN (htail _ (pairTail_of_not_signed hfresh)) hr (hx ▸ hcov)

end fresh

/-! ## The verifier's reads -/

section reads

/-- The reads of the classical verifier in the sponge view: at most `920` permutation calls,
`3` cells (`k`, `k'`, `h`) each. -/
def verifierReads : ℕ := 3 * 920

/-- The additive cost of a read at Keccak sizes. -/
theorem keepCost_keccak_eq (ε : ℝ≥0∞) :
    keepCost KeccakRate KeccakCapacity ε = ε + 2 / 2 ^ 1088 + 2 / 2 ^ 512 := by
  rw [keepCost, card_keccakRate, card_keccakCapacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {Nh : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **The verifier's reads on the QRPM event**: on an extension of the hardwired runtime, from an
operator of database grade at most `t` with no decompressed `⊥`, `n` reads that keep the memory
(`t + n ≤ N`) end with `√w ≤ n √(ε tr ρ) + √(w ρ + n keepCost ε tr ρ)`, at the event's fresh rate
`ε = qrpmRate (Nh + (N + 1)) d` with at most `Nh` hardwired cells. -/
theorem rpow_inv_two_eventWeight_qrpmReads_le
    [DecidablePred (· ∈ qrpmBad π Nh structTgt covTail d)] (hπ : PermGood π 18)
    (W₀ : Hw KeccakRate KeccakCapacity) (m₀ : M) {T : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (T.In j × QReg.of (HwReg KeccakRate KeccakCapacity M))
      (T.Out j × QReg.of (HwReg KeccakRate KeccakCapacity M)) (T.Result j))
    (h'nb : StepsKeepNoBot step')
    (h'g : ∀ j r t (σ : Matrix (T.In j × HwReg KeccakRate KeccakCapacity M)
        (T.In j × HwReg KeccakRate KeccakCapacity M) ℂ),
      QuerySupportedOn (fun q : T.In j × HwReg KeccakRate KeccakCapacity M ↦ dbGrade q.2.1)
          (Set.Iic t) σ →
        QuerySupportedOn (fun q : T.Out j × HwReg KeccakRate KeccakCapacity M ↦ dbGrade q.2.1)
          (Set.Iic (t + 1)) ((step' j).branch r σ))
    (N : ℕ) {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L ((hwSpec KeccakRate KeccakCapacity M).sum T) Ω A) {n t : ℕ}
    (hy : IPFunctor.IFreeM.IsChargeBound y (portCharge fun _ ↦ 1) n)
    (hyk : IPFunctor.IFreeM.IsChargeBound y
      (portCharge (nonKeep KeccakRate KeccakCapacity M T)) 0) (htn : t + n ≤ N)
    {ρ : Matrix (A × HwReg KeccakRate KeccakCapacity M) (A × HwReg KeccakRate KeccakCapacity M) ℂ}
    (hρ : ρ.PosSemidef)
    (hg : QuerySupportedOn (fun m : A × HwReg KeccakRate KeccakCapacity M ↦ dbGrade m.2.1)
      (Set.Iic t) ρ)
    (hnb : QuerySupportedOn (fun m : A × HwReg KeccakRate KeccakCapacity M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg KeccakRate KeccakCapacity M) ρ)) :
    ((spongeHardwiredRuntime KeccakRate KeccakCapacity W₀ m₀).extend (t := T) step').eventWeight I
        (hwProjector (qrpmBad π Nh structTgt covTail d)) y ρ ^ (2⁻¹ : ℝ) ≤
      n * (qrpmRate (Nh + (N + 1)) d * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential (hwProjector (qrpmBad π Nh structTgt covTail d)) ρ +
          n * keepCost KeccakRate KeccakCapacity (qrpmRate (Nh + (N + 1)) d) *
            ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_eventWeight_keepReads_le (qrpmBad π Nh structTgt covTail d)
    (fun W m ↦ upClosed_slice_qrpmBad W m) W₀ m₀ step' h'nb h'g (qrpmRate_ne_top _ d)
    (fun W m ↦ freshBound_slice_qrpmBad hπ (N + 1) W m) I y hy hyk htn hρ hg hnb
  rwa [tsum_rpow_inv_two_ite] at h

end reads

end leanSphincs.QuantumGame.Qrpm.Event

end
