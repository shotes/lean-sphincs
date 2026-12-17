module

public import Proof.Quantum.StaticWave.WotsProg
public import Proof.Quantum.StaticWave.WotsCongr
public import Proof.Quantum.Layout.Block
public import Proof.Quantum.Sponge.Typed
public import Proof.Spec.LiftRpm
public import Proof.Rpm.Cost

@[expose] public section

/-!
# The key-message derivations as permutation programs

Each Keccak-256 call is a sponge over the permutation (`hashProg`, the forward program of
`Rpm.twoHashFwd`), so what an active key signs is computed by a forward program `keyProg` that
returns `keyMessageValue` over `σ` (`run_keyProg`) and queries at most `keyMessageCost` inputs
(`qcount_keyProg`).

**No query is an encoding trial unless an answer has zero capacity** (`safe_keyProg`). A trial
state is the first permutation input of a one-block `66`-byte encoding input, with zero capacity
lanes (`TrialState`). The first input of a sponge call of the derivations is not a trial state: its
input is not `66` bytes long, or is not one block and does not start with the address of an encoding
(`Clear`, `firstInput_not_trial`). Every later input of a sponge call has the capacity of an answer of
the permutation (`absorbWith`), and so is not a trial state as long as no answer has zero capacity
(`ZeroCap`, at most `2^1088` states).
-/

open OracleComp OracleSpec Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave.Wots

open leanSphincs.Quantum.Selection leanSphincs.Concrete leanSphincs.Security Keccak
  leanSphincs.Quantum.Layout leanSphincs.Model

/-! ### Zero capacity -/

/-- A state whose capacity lanes are zero. -/
def ZeroCapacity (s : KeccakState) : Prop := ∀ i : Fin 25, 17 ≤ i.val → lane s i.val = 0

noncomputable instance : DecidablePred ZeroCapacity := Classical.decPred _

/-- Every finite set has at most `2^1088` zero-capacity states. -/
theorem card_filter_zeroCapacity_le (T : Finset KeccakState) :
    #(T.filter ZeroCapacity) ≤ 2 ^ 1088 := by
  have h := Fintype.card_le_of_injective
    (fun s : T.filter ZeroCapacity ↦ fun i : Fin 17 ↦ (lane s.1 i.val).toFin) ?_
  · rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show UInt64.size = 2 ^ 64 from rfl, ← pow_mul, show 64 * 17 = 1088 from rfl] at h
    exact h
  · rintro ⟨s, hs⟩ ⟨s', hs'⟩ e
    have hz := (mem_filter.1 hs).2
    have hz' := (mem_filter.1 hs').2
    refine Subtype.ext (Vector.ext fun i hi ↦ ?_)
    rw [← Lanes.lane_eq_getElem s i hi, ← Lanes.lane_eq_getElem s' i hi]
    by_cases h17 : i < 17
    · exact UInt64.toFin_inj.mp (congrFun e ⟨i, h17⟩)
    · rw [hz ⟨i, hi⟩ (by simp; omega), hz' ⟨i, hi⟩ (by simp; omega)]

/-- The trial states: first permutation inputs of one-block encoding inputs. -/
def TrialState [Params] (s : KeccakState) : Prop :=
  ∃ (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (payload : HashInput), payload.length = hashBytes + 4 ∧
    s = firstInput padFirst (tweakableHashInput parameter (.encoding lay tree leaf) payload)

theorem TrialState.zeroCapacity [Params] {s : KeccakState} (h : TrialState s) : ZeroCapacity s := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact fun i hi ↦ capacity_firstInput _ _ hi

theorem trialState_absorbOne [Params] (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput} (hm : message.length = hashBytes)
    (c : ℕ) : TrialState (QuantumBridge.absorbOne (trial parameter lay tree leaf message c)) :=
  ⟨parameter, lay, tree, leaf, message ++ bytesBE 4 (BitVec.ofNat counterBits c),
    by rw [List.length_append, hm, bytesBE_length 4 (BitVec.ofNat counterBits c)], rfl⟩

/-- The first permutation input of a `Clear` input is not a trial state. -/
theorem firstInput_not_trial [Params] {x : HashInput} (hx : Clear x) :
    ¬TrialState (firstInput padFirst x) := by
  rintro ⟨parameter, lay, tree, leaf, payload, hp, h⟩
  have hb := firstInput_inj.mp h
  have hy : (tweakableHashInput parameter (.encoding lay tree leaf) payload).length = 66 := by
    rw [Short.tweakableHashInput_length, hp, hashBytes_eq]
  rcases hx.2 with hlt | hpre
  · have e := (firstBlock_inj_of_lt (by decide) (by decide) hlt (by omega) hb).1
    exact hx.1.1.2 (by rw [e, hy, encLength_eq])
  · have hlen : 136 ≤ x.length := by
      by_contra hlt
      have e := (firstBlock_inj_of_lt (by decide) (by decide) (by omega) (by omega) hb).1
      exact hx.1.1.2 (by rw [e, hy, encLength_eq])
    have hn := hashBytes_eq
    have e := take_eq_of_firstBlock_eq (k := hashBytes + 22) (by omega) (by omega) (by omega) hb
    rw [take_tweakableHashInput] at e
    exact hpre parameter lay tree leaf e

/-! ### Safe programs -/

/-- No query of the program is a trial state, as long as no answer has zero capacity. -/
def Safe [Params] {β : Type} (c : Prog KeccakState β) : Prop :=
  ∀ g : KeccakState → KeccakState, (∀ s ∈ queried g c, ¬ZeroCapacity (g s)) →
    ∀ s ∈ queried g c, ¬TrialState s

theorem Safe.pure [Params] {β : Type} (a : β) : Safe (pure a : Prog KeccakState β) :=
  fun g _ s hs ↦ by simp at hs

theorem Safe.bind [Params] {β γ : Type} {c : Prog KeccakState β}
    {k : β → Prog KeccakState γ} (hc : Safe c) (hk : ∀ a, Safe (k a)) : Safe (c >>= k) := by
  intro g hg s hs
  rw [queried_bind] at hg hs
  rcases mem_union.1 hs with hs | hs
  · exact hc g (fun s hs ↦ hg s (mem_union_left _ hs)) s hs
  · exact hk _ g (fun s hs ↦ hg s (mem_union_right _ hs)) s hs

theorem Safe.map [Params] {β γ : Type} {c : Prog KeccakState β} (f : β → γ) (hc : Safe c) :
    Safe (f <$> c) := by
  rw [map_eq_bind_pure_comp]
  exact hc.bind fun _ ↦ Safe.pure _

/-- The forward call. -/
abbrev callQ (s : KeccakState) : Prog KeccakState KeccakState :=
  liftM ((KeccakState →ₒ KeccakState).query s)

theorem queried_callQ (g : KeccakState → KeccakState) (s : KeccakState) :
    queried g (callQ s) = {s} := by
  rw [← bind_pure (callQ s), callQ, queried_query_bind]
  rfl

theorem queried_map {β γ : Type} (g : KeccakState → KeccakState) (f : β → γ)
    (c : Prog KeccakState β) : queried g (f <$> c) = queried g c := by
  rw [map_eq_bind_pure_comp, queried_bind]
  simp

theorem run_map {β γ : Type} (g : KeccakState → KeccakState) (f : β → γ)
    (c : Prog KeccakState β) : run g (f <$> c) = f (run g c) := by
  rw [map_eq_bind_pure_comp, run_bind]
  rfl

theorem QCount.map {β γ : Type} {c : Prog KeccakState β} {n : ℕ} (f : β → γ) (hc : QCount c n) :
    QCount (f <$> c) n := fun g ↦ by
  rw [queried_map]
  exact hc g

/-- Absorbing from a state with nonzero capacity, against answers with nonzero capacity: every
query has nonzero capacity. -/
theorem absorbWith_capacity (first : UInt8) : ∀ (n : ℕ) (st : KeccakState) (data : List UInt8)
    (g : KeccakState → KeccakState), ¬ZeroCapacity st →
    (∀ s ∈ queried g (absorbWith callQ first n st data), ¬ZeroCapacity (g s)) →
    ∀ s ∈ queried g (absorbWith callQ first n st data), ¬ZeroCapacity s
  | 0, st, data, g, hst, _, s, hs => by
    rw [absorbWith, absorbBlockWith_eq, queried_callQ, mem_singleton] at hs
    subst hs
    exact fun h ↦ hst fun i hi ↦ (capacity_absorbInput st _ hi).symm.trans (h i hi)
  | n + 1, st, data, g, hst, hg, s, hs => by
    rw [absorbWith, absorbBlockWith_eq] at hg hs
    rw [queried_query_bind] at hg hs
    rcases mem_insert.1 hs with rfl | hs
    · exact fun h ↦ hst fun i hi ↦ (capacity_absorbInput st _ hi).symm.trans (h i hi)
    · exact absorbWith_capacity first n _ _ g (hg _ (mem_insert_self _ _))
        (fun s hs ↦ hg s (mem_insert_of_mem hs)) s hs

theorem qcount_absorbWith (first : UInt8) : ∀ (n : ℕ) (st : KeccakState) (data : List UInt8),
    QCount (absorbWith callQ first n st data) (n + 1)
  | 0, st, data => fun g ↦ by
    rw [absorbWith, absorbBlockWith_eq, queried_callQ, card_singleton]
  | n + 1, st, data => by
    rw [absorbWith, absorbBlockWith_eq]
    exact QCount.query_bind fun _ ↦ qcount_absorbWith first n _ _

section Hash

variable [Params]

/-- One Keccak-256 call as a forward program: the sponge over the permutation. -/
def hashProg (x : HashInput) : Prog KeccakState HashOutput := Rpm.twoHashFwd (.inl x)

theorem hashProg_eq (x : HashInput) :
    hashProg x = Rpm.keccakReading <$> (Digest256.toBytes <$> keccak256With callQ x) := rfl

theorem run_hashProg (σ : Equiv.Perm KeccakState) (x : HashInput) :
    run σ (hashProg x) = Spec.keccakOf σ x := by
  rw [run_eq_simulateQ]
  exact congrFun (Spec.fnImpl_compose_twoHashFwd σ) (.inl x)

theorem qcount_hashProg (x : HashInput) : QCount (hashProg x) (Cost.callCost x.length) := by
  rw [hashProg_eq]
  refine QCount.map _ (QCount.map _ ?_)
  rw [keccak256With]
  exact (qcount_absorbWith padFirst _ _ x).bind (fun _ ↦ QCount.pure _ 0)
    (by rw [Cost.callCost, rate])

theorem safe_hashProg {x : HashInput} (hx : Clear x) : Safe (hashProg x) := by
  rw [hashProg_eq]
  refine Safe.map _ (Safe.map _ ?_)
  rw [keccak256With_eq]
  intro g hg s hs
  rw [queried_query_bind] at hg hs
  rcases mem_insert.1 hs with rfl | hs
  · exact firstInput_not_trial hx
  · have h0 : ¬ZeroCapacity (g (firstInput padFirst x)) := hg _ (mem_insert_self _ _)
    rw [queried_bind] at hs hg
    rcases mem_union.1 hs with hs | hs
    · intro ht
      by_cases hlt : x.length < 136
      · simp [hlt] at hs
      · simp only [hlt, ↓reduceIte] at hs hg
        exact absorbWith_capacity padFirst _ _ _ g h0
          (fun s hs' ↦ hg s (mem_insert_of_mem (mem_union_left _ hs'))) s hs ht.zeroCapacity
    · simp at hs

/-- The Keccak-256 calls of a computation over `HashSpec`, as sponges over the permutation. -/
def hashImpl : QueryImpl HashSpec (Prog KeccakState) := fun x ↦ hashProg x

theorem run_simulate {α : Type} (σ : Equiv.Perm KeccakState) (oa : OracleComp HashSpec α) :
    run σ (simulateQ hashImpl oa) = evalWithAnswerFn (Spec.keccakOf σ) oa := by
  rw [run_eq_simulateQ, evalWithAnswerFn, evalWithAnswerFn]
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply
    (so' := (fun x ↦ (σ x : Id KeccakState) : QueryImpl (KeccakState →ₒ KeccakState) Id))
    (so := hashImpl) (impl := Spec.keccakOf σ) (fun x ↦ ?_) oa
  exact (run_eq_simulateQ σ (hashProg x)).symm.trans (run_hashProg σ x)

theorem safe_simulate {α : Type} {oa : OracleComp HashSpec α} (h : Within Clear oa) :
    Safe (simulateQ hashImpl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact Safe.pure a
  | query_bind x k ih =>
    rw [Within, isQueryBoundP_query_bind_iff] at h
    have hx : Clear x := by
      rcases h.1 with hnot | hzero
      · exact Classical.not_not.mp hnot
      · omega
    have hk : ∀ u, Within Clear (k u) := fun u ↦ by
      have := h.2 u
      split at this <;> simpa [Within] using this
    rw [simulateQ_bind, simulateQ_spec_query]
    exact (safe_hashProg hx).bind fun u ↦ ih u (hk u)

theorem qcount_simulate {α : Type} {oa : OracleComp HashSpec α} {C : ℕ}
    (h : Rpm.Cost.CostAtMost (spec := HashSpec) oa C) : QCount (simulateQ hashImpl oa) C := by
  induction oa using OracleComp.inductionOn generalizing C with
  | pure a => exact QCount.pure a C
  | query_bind x k ih =>
    rw [Rpm.Cost.CostAtMost, Transfer.isWeightBound_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    have hw : Rpm.Cost.KeccakWeight.weight HashSpec x = Cost.callCost x.length := rfl
    exact (qcount_hashProg x).bind (fun u ↦ ih u (h.2 u)) (by
      have := h.1
      rw [hw] at this ⊢
      omega)

end Hash

end leanSphincs.QuantumGame.StaticWave.Wots

end
