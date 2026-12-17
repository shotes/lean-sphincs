module

public import Proof.Qrom.Assembly.SelectionCostEvent

@[expose] public section

/-! # The per-call cost of the signer's WOTS+C trial reads

The signer's trial of the key `K` reads the encoding cell `z` (`trialRead`) and, on acceptance
(the output decodes to a codeword `w`) of a still unselected key, records the selection `(z, pack w)`
(`selPick`, `selUpd`); a rejected trial, a read of an already selected key and an empty outcome keep
the memory.

* **The memory is the honest selection** (`selTrials_self`, `honestSel_eq_selTrials`): running the
  trials of `K` from an unselected memory against the oracle `f = out ∘ H` ends with EventEnc's
  `honestSel`, the other keys untouched (`selTrials_apply_ne`). Hence an encoding match is an Enc hit
  of the memory the runtime actually holds (`encTgt_of_match_selTrials`).
* **A trial read only adds targets** to the selection-monotone event `BadS` (`readGrowth_selUpd`):
  an accepted trial of an unselected key adds the digest `pack w = truncateHash (out v)` to the other
  encoding cells of `K`; the dummy target stays.
* **The joint per-call bound** (`potential_trialRead_le`): on a state with no decompressed `⊥` at
  `z`, for every `s > 0`,
  `∑ w' ≤ w + (1 + s) ∑ selA σ + (1 + 1/s) ∑ selP σ`, with, per basis state,
  - `selA = (2 (2 · 2^96 + C · 2^96) + 2) / 2^256` on an empty unhardwired `z`, where `C` counts
    the other recorded or hardwired encoding cells of `K` **while `K` is unselected** (`0` once
    selected): the own target (Enc or dummy digest, `2 · 2^96` values) plus the acceptances whose
    digest a recorded cell of `K` already carries;
  - `2 / 2^256` on a recorded `z`; on a hardwired `z`, `1` only if its value is accepted for an
    unselected `K` and co-hits another cell of `K`;
  - `selP`: `z` recorded with a value in its own target, or accepted for an unselected `K` with a
    co-hit.
  No acceptance rate enters per call: the selection cost is paid only on the qualifying reads,
  i.e. the reads of an unselected key (`selA_le_of_selected`: a selected key pays its own target).
* **The square-root form** (`potential_trialRead_le_sqrt`): `(√w + √(∑ selE σ))² + ∑ selD σ +
  2 √(∑ selE σ · ∑ selM σ)` with `selE = (2 + C) / 2^160` on the empty read cells (`selE_eq`), the
  diagonal `selD` and the recorded co-hits `selM`; a recorded read cell in its own target pays only
  `2 / 2^256`. `SelectionCostMono` carries these `BadS` costs to the forgery event `BadE`.
-/

open scoped ENNReal ComplexOrder

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment
  TargetSum

variable [Params]

/-! ### The memory update of a trial -/

/-- **The selection update of a trial read** of the key `K` at the cell `z`: an accepted value of
an unselected key selects `(z, pack w)`; otherwise the memory is kept. -/
noncomputable def selPick (K : OtsKey) (z : Address) (sel : SelMem) :
    Option DigestResponse → SelMem
  | some y => (TargetSum.decodeOutput (out y)).elim sel fun w ↦
      if sel K = none then Function.update sel K (some (z, pack w)) else sel
  | none => sel

theorem selPick_some (K : OtsKey) (z : Address) (sel : SelMem) (y : DigestResponse) :
    selPick K z sel (some y) = (TargetSum.decodeOutput (out y)).elim sel fun w ↦
      if sel K = none then Function.update sel K (some (z, pack w)) else sel :=
  rfl

/-- A trial keeps the memory, or selects an accepted value of an unselected key. -/
theorem selPick_spec (K : OtsKey) (z : Address) (sel : SelMem) (o : Option DigestResponse) :
    selPick K z sel o = sel ∨ (sel K = none ∧ ∃ y w, o = some y ∧
      TargetSum.decodeOutput (out y) = some w ∧
      selPick K z sel o = Function.update sel K (some (z, pack w))) := by
  rcases o with _ | y
  · exact .inl rfl
  · rw [selPick_some]
    rcases hd : TargetSum.decodeOutput (out y) with _ | w
    · exact .inl rfl
    · by_cases hK : sel K = none
      · exact .inr ⟨hK, y, w, rfl, hd, ite_eq_left hK⟩
      · exact .inl (ite_eq_right hK)

theorem selPick_of_ne_none {K : OtsKey} {sel : SelMem} (h : sel K ≠ none) (z : Address)
    (o : Option DigestResponse) : selPick K z sel o = sel := by
  rcases selPick_spec K z sel o with h' | ⟨h', -⟩
  · exact h'
  · exact absurd h' h

theorem selPick_apply_ne {K K' : OtsKey} (hK : K' ≠ K) (z : Address) (sel : SelMem)
    (o : Option DigestResponse) : selPick K z sel o K' = sel K' := by
  rcases selPick_spec K z sel o with h | ⟨_, _, _, _, _, h⟩
  · rw [h]
  · rw [h, Function.update_of_ne hK]

/-- The trial update on the memory of runtime 2: the selections move, the label and the rest stay. -/
noncomputable def selUpd {Sr M : Type} (K : OtsKey) (z : Address) (m : Finset Sr × (M × SelMem))
    (o : Option DigestResponse) : Finset Sr × (M × SelMem) :=
  (m.1, m.2.1, selPick K z m.2.2 o)

/-- **The trial read** of the key `K` at its encoding cell `z`. -/
noncomputable abbrev trialRead {Sr M : Type} (K : OtsKey) (z : Address) :
    HwRead DigestResponse Address (Finset Sr × (M × SelMem)) :=
  .readH z (selUpd K z)

/-! ### Enc digests under a selection -/

theorem encDigest_update_self (sel : SelMem) (K : OtsKey) (c : Address) (d : Digest)
    (x : Address) :
    encDigest (Function.update sel K (some (c, d))) K x = if x = c then none else some d := by
  unfold encDigest
  rw [Function.update_self]

theorem encDigest_update_ne (sel : SelMem) {K K' : OtsKey} (h : K' ≠ K)
    (o : Option (Address × Digest)) (x : Address) :
    encDigest (Function.update sel K o) K' x = encDigest sel K' x := by
  unfold encDigest
  rw [Function.update_of_ne h]

theorem encDigest_of_none {sel : SelMem} {K : OtsKey} (h : sel K = none) (x : Address) :
    encDigest sel K x = some (pack ReferenceChoice.dummyWord) := by
  unfold encDigest
  rw [h]

/-- **A trial keeps every Enc value**, as an Enc value or a dummy hit. -/
theorem encTgt_selPick_mono (P : PublicParameter) {K : OtsKey} {z : Address} {sel : SelMem}
    {o : Option DigestResponse} {x : Address} {y : DigestResponse} (hy : y ∈ encTgt P sel x) :
    y ∈ encTgt P (selPick K z sel o) x ∨ y ∈ dumTgt P x := by
  obtain ⟨K', hK', hd⟩ := hy
  rcases selPick_spec K z sel o with h | ⟨hK, _, w, _, _, h⟩
  · left
    rw [h]
    exact ⟨K', hK', hd⟩
  · by_cases hKK : K' = K
    · subst hKK
      right
      rw [encDigest_of_none hK] at hd
      exact ⟨⟨K', hK'⟩, (Option.some.inj hd).symm⟩
    · left
      rw [h]
      exact ⟨K', hK', by rw [encDigest_update_ne sel hKK]; exact hd⟩

/-- **A trial adds only the accepted digest** on the other encoding cells of an unselected key. -/
theorem encTgt_selPick_ext (P : PublicParameter) {K : OtsKey} {z : Address} {sel : SelMem}
    {v : DigestResponse} {x : Address} {y : DigestResponse}
    (hy : y ∈ encTgt P (selPick K z sel (some v)) x) :
    y ∈ encTgt P sel x ∨ (x ≠ z ∧ (∃ w, TargetSum.decodeOutput (out v) = some w) ∧
      (sel K = none ∧ EncCell P K x) ∧ truncateHash (out y) = truncateHash (out v)) := by
  obtain ⟨K', hK', hd⟩ := hy
  rcases selPick_spec K z sel (some v) with h | ⟨hK, y', w, hy', hw, h⟩
  · left
    rw [h] at hd
    exact ⟨K', hK', hd⟩
  · obtain rfl := Option.some.inj hy'
    rw [h] at hd
    by_cases hKK : K' = K
    · subst hKK
      rw [encDigest_update_self] at hd
      by_cases hx : x = z
      · rw [ite_eq_left hx] at hd
        cases hd
      · rw [ite_eq_right hx] at hd
        exact .inr ⟨hx, ⟨w, hw⟩, ⟨hK, hK'⟩,
          (Option.some.inj hd).symm.trans (truncateHash_of_decode hw).symm⟩
    · left
      rw [encDigest_update_ne sel hKK] at hd
      exact ⟨K', hK', hd⟩

/-! ### The growth of the trial read -/

/-- The qualifying values of a trial: the accepted ones. -/
def selQ {Sr M : Type} (_m : Finset Sr × (M × SelMem)) (v : DigestResponse) : Prop :=
  ∃ w, TargetSum.decodeOutput (out v) = some w

/-- The qualifying cells of a trial of `K`: the encoding cells of `K`, while `K` is unselected. -/
def selR (P : PublicParameter) {Sr M : Type} (K : OtsKey) (m : Finset Sr × (M × SelMem))
    (x : Address) : Prop :=
  m.2.2 K = none ∧ EncCell P K x

/-- The fingerprint of a value: its 160-bit digest. -/
def digOf (y : DigestResponse) : Digest := truncateHash (out y)

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)

variable {M : Type} (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop)

/-- **A trial read is a growing read of `BadS`.** -/
theorem readGrowth_selUpd {Sr : Type} (K : OtsKey) (z : Address) :
    ReadGrowth (tgtS P ots fts sur v root S ex (Sr := Sr)) (selUpd K z) z selQ (selR P K)
      digOf where
  mono W m o x y hy := by
    rcases hy with ((h | h) | h) | h
    · exact .inl (.inl (.inl h))
    · rcases encTgt_selPick_mono P (K := K) (z := z) (sel := m.2.2) (o := o) h with h' | h'
      · exact .inl (.inl (.inr h'))
      · exact .inr h'
    · exact .inl (.inr h)
    · exact .inr h
  ext W m v' x y hy := by
    rcases hy with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.inl h)))
    · rcases encTgt_selPick_ext P (K := K) (z := z) (sel := m.2.2) (v := v') h with h' | h'
      · exact .inl (.inl (.inl (.inr h')))
      · exact .inr h'
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)

/-- **The fibers of the digest**: at most `2^96` values per digest. -/
theorem card_digOf_le (d : Digest) (B : Finset DigestResponse) (hB : ∀ y ∈ B, digOf y = d) :
    B.card ≤ 2 ^ 96 :=
  (Finset.card_le_card (subset_univ_filter (q := fun y ↦ truncateHash (out y) = d) hB)).trans
    (card_filter_le_of_imp _ d fun _ h ↦ h)

/-- **The linear weight of a trial read** of `K` at `z`, per basis state. -/
noncomputable def selA {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    (K : OtsKey) (z : Address)
    (q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) : ℝ :=
  growA z selQ (selR P K) digOf (2 * 2 ^ 96) (2 ^ 96) q

/-- **The recorded weight of a trial read** of `K` at `z`, per basis state. -/
noncomputable def selP {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    (K : OtsKey) (z : Address)
    (q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) : ℝ :=
  growP (tgtS P ots fts sur v root S ex (Sr := Sr)) z selQ (selR P K) digOf q

open _root_.Quantum in
/-- **The joint per-call bound of a trial read**: on a state with no decompressed `⊥` at the read
cell, for every `s > 0` the `BadS` weight after the read, with the memory update on acceptance, is
at most the weight before plus `(1 + s) ∑ selA σ + (1 + 1/s) ∑ selP σ`. -/
theorem potential_trialRead_le {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M]
    [DecidableEq M] {K : OtsKey} {z : Address} (hz : EncCell P K z)
    {σ : Matrix (Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem)))
      (Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) ℂ}
    (hσ : σ.PosSemidef) (hnb : ReadNoBot (trialRead (Sr := Sr) (M := M) K z) σ) {s : ℝ}
    (hs : 0 < s) :
    ∑' r, _root_.Quantum.QuantumRuntime.potential (hwProjector (BadS P ots fts sur v root S ex Sr))
        (MatrixMap.conj (hwReadKraus (trialRead K z) r) σ) ≤
      _root_.Quantum.QuantumRuntime.potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ +
        (ENNReal.ofReal (1 + s) * ENNReal.ofReal (∑ q, selA P K z q * (σ q q).re) +
          ENNReal.ofReal (1 + s⁻¹) *
            ENNReal.ofReal (∑ q, selP P ots fts sur v root S ex K z q * (σ q q).re)) :=
  potential_readH_growth_le (readGrowth_selUpd P ots fts sur v root S ex K z)
    (fun W m B hB ↦ card_tgtS_encCell_le P ots fts sur v root S ex hz W m B hB) card_digOf_le
    hσ hnb hs

/-- **The empty-to-recorded weight of a trial read** of `K` at `z`, per basis state. -/
noncomputable def selE {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    (K : OtsKey) (z : Address)
    (q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) : ℝ :=
  growE z (selR P K) (2 * 2 ^ 96) (2 ^ 96) q

/-- **The diagonal weight of a trial read** of `K` at `z`, per basis state. -/
noncomputable def selD {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    (K : OtsKey) (z : Address)
    (q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) : ℝ :=
  growD z selQ (selR P K) digOf (2 * 2 ^ 96) (2 ^ 96) q

/-- **The moving weight of a trial read** of `K` at `z`: its read cell recorded with an accepted
value of the unselected key `K` whose digest another encoding cell of `K` carries. -/
noncomputable def selM {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    (K : OtsKey) (z : Address)
    (q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) : ℝ :=
  growM z selQ (selR P K) digOf q

open _root_.Quantum in
/-- **The joint per-call bound of a trial read, square-root form**: on a state with no
decompressed `⊥` at the read cell, the `BadS` weight after the read is at most
`(√w + √(∑ selE σ))² + ∑ selD σ + 2 √(∑ selE σ · ∑ selM σ)`. With `C` the other recorded
encoding cells of the unselected key, `selE = (2 + C) · 2^-160` on the empty read cells
(`selE_eq`), so the trial reads are priced like sponge calls at the rate `(2 + C) 2^-160`; a
recorded read cell in its own target costs only `2/2^256`. -/
theorem potential_trialRead_le_sqrt {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M]
    [DecidableEq M] {K : OtsKey} {z : Address} (hz : EncCell P K z)
    {σ : Matrix (Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem)))
      (Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))) ℂ}
    (hσ : σ.PosSemidef) (hnb : ReadNoBot (trialRead (Sr := Sr) (M := M) K z) σ) :
    ∑' r, QuantumRuntime.potential (hwProjector (BadS P ots fts sur v root S ex Sr))
        (MatrixMap.conj (hwReadKraus (trialRead K z) r) σ) ≤
      (QuantumRuntime.potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (∑ q, selE P K z q * (σ q q).re) ^ (2⁻¹ : ℝ)) ^ 2 +
      (ENNReal.ofReal (∑ q, selD P K z q * (σ q q).re) +
        2 * (ENNReal.ofReal (∑ q, selE P K z q * (σ q q).re) *
          ENNReal.ofReal (∑ q, selM P K z q * (σ q q).re)) ^ (2⁻¹ : ℝ)) :=
  potential_readH_growth_le_sqrt (readGrowth_selUpd P ots fts sur v root S ex K z)
    (fun W m B hB ↦ card_tgtS_encCell_le P ots fts sur v root S ex hz W m B hB) card_digOf_le
    hσ hnb

theorem card_digestResponse_real : (Fintype.card DigestResponse : ℝ) = 2 ^ 256 := by
  rw [card_bits]
  norm_num

open scoped Classical in
/-- **The rate of a trial read**: on an empty, unhardwired read cell, `selE = (2 + C) / 2^160`,
`C` the other recorded or hardwired encoding cells of `K` while `K` is unselected. -/
theorem selE_eq {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
    {K : OtsKey} {z : Address}
    {q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))}
    (h : q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    selE P K z q =
      (2 + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ selR P K q.2.2.2 x) : ℝ)) / 2 ^ 160 := by
  unfold selE growE
  rw [ite_eq_left h, card_digestResponse_real, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

/-- **A selected key pays its own target only**: once `K` is selected the linear weight of its
trial reads is at most `(2 · 2 · 2^96 + 2) / 2^256` (no co-hit, no acceptance cost). -/
theorem selA_le_of_selected {Sr : Type} [Fintype Sr] [DecidableEq Sr] [Fintype M]
    [DecidableEq M] {K : OtsKey} {z : Address}
    {q : Unit × RomReg Address DigestResponse (Finset Sr × (M × SelMem))}
    (hK : q.2.2.2.2.2 K ≠ none) :
    selA P K z q ≤ (2 * (2 * 2 ^ 96 : ℝ) + 2) / Fintype.card DigestResponse := by
  have hN : (0 : ℝ) < Fintype.card DigestResponse := Nat.cast_pos.2 Fintype.card_pos
  have hR : ∀ x, ¬ (fun x ↦ x ≠ z ∧ selR P K q.2.2.2 x) x := fun _ h ↦ hK h.2.1
  unfold selA growA
  by_cases hW : q.2.2.1.1 z = none
  · rw [ite_eq_left hW]
    by_cases hD : q.2.1.1 z = none
    · rw [ite_eq_left hD, cellCount_eq_zero_of_forall hR]
      push_cast
      norm_num
    · rw [ite_eq_right hD]
      gcongr
      norm_num
  · rw [ite_eq_right hW, ite_eq_right fun ⟨_, _, _, h⟩ ↦
      not_coHit_of_forall (fun x h' ↦ hK h'.1) _ _ h]
    positivity

/-! ### The trials of a key: the memory is the honest selection -/

/-- The trial cell of the key `K` at the counter `c` for the message `msg`. -/
def trialCell (K : OtsKey) (msg : HashInput) (c : Counter) : Address :=
  address (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c)

/-- **The selections after the trials** of `K` at the counters `c, c + 1, …, c + n - 1`, each read
of the oracle `H` updating the memory by `selPick`. -/
noncomputable def selTrials (H : Address → DigestResponse) (K : OtsKey) (msg : HashInput) :
    ℕ → ℕ → SelMem → SelMem
  | 0, _, sel => sel
  | n + 1, c, sel => selTrials H K msg n (c + 1)
      (selPick K (trialCell P K msg (BitVec.ofNat counterBits c)) sel
        (some (H (trialCell P K msg (BitVec.ofNat counterBits c)))))

theorem selTrials_of_ne_none (H : Address → DigestResponse) {K : OtsKey} (msg : HashInput)
    {sel : SelMem} (h : sel K ≠ none) (n c : ℕ) : selTrials P H K msg n c sel = sel := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [selTrials, selPick_of_ne_none h]
    exact ih (c + 1)

/-- **The trials of `K` leave the other keys untouched.** -/
theorem selTrials_apply_ne (H : Address → DigestResponse) {K K' : OtsKey} (hK : K' ≠ K)
    (msg : HashInput) (n c : ℕ) (sel : SelMem) : selTrials P H K msg n c sel K' = sel K' := by
  induction n generalizing c sel with
  | zero => rfl
  | succ n ih =>
    rw [selTrials, ih, selPick_apply_ne hK]

theorem eval_encode (f : QueryImpl HashSpec Id) (l : Layer) (t : TreeIndex) (e : LeafIndex)
    (msg : HashInput) (c : Counter) :
    evalWithAnswerFn f (encode P l t e msg c : OracleComp HashSpec (Option Encoding)) =
      TargetSum.decodeOutput (f (Wots.encodingInput P l t e msg c)) := by
  simp only [encode, evalWithAnswerFn_bind, Completeness.eval_oracleHash, evalWithAnswerFn_pure,
    Wots.encodingInput]

/-- **The trials compute the first encoding**: from an unselected memory, the trials of `K`
against the oracle `f = out ∘ H` select the first accepted counter's cell and digest. -/
theorem selTrials_self (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (K : OtsKey) {msg : HashInput} (hm : msg.length = hashBytes) (n c : ℕ) {sel : SelMem}
    (hsel : sel K = none) :
    selTrials P H K msg n c sel K =
      (Prefix.firstEncoding f P K.1 K.2.1 K.2.2 msg n c).map fun pair ↦
        (address (Wots.encodingInput P K.1 K.2.1 K.2.2 msg pair.1), pack pair.2) := by
  induction n generalizing c sel with
  | zero => simp only [selTrials, Prefix.firstEncoding, Option.map_none, hsel]
  | succ n ih =>
    have hl := length_encInput P K (BitVec.ofNat counterBits c) hm
    have hfx := hf _ (hl.le.trans (by norm_num)) (by rw [hl]; norm_num)
    have he : evalWithAnswerFn f (encode P K.1 K.2.1 K.2.2 msg (BitVec.ofNat counterBits c) :
        OracleComp HashSpec (Option Encoding)) =
        TargetSum.decodeOutput (out (H (trialCell P K msg (BitVec.ofNat counterBits c)))) := by
      rw [eval_encode]
      exact congrArg _ hfx
    rcases hd : TargetSum.decodeOutput (out (H (trialCell P K msg (BitVec.ofNat counterBits c))))
      with _ | w
    · simp only [selTrials, Prefix.firstEncoding, he, hd, selPick_some, Option.elim_none]
      exact ih (c + 1) hsel
    · simp only [selTrials, Prefix.firstEncoding, he, hd, selPick_some, Option.elim_some,
        hsel, ↓reduceIte, Option.map_some]
      rw [selTrials_of_ne_none P H msg (by rw [Function.update_self]; exact Option.some_ne_none _),
        Function.update_self]
      rfl

/-- **The trials of a signed key record the honest selection.** -/
theorem honestSel_eq_selTrials (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (K : OtsKey) {refMsg : HashInput} (hm : refMsg.length = hashBytes) {sel : SelMem}
    (hsel : sel K = none) :
    honestSel P f K refMsg = selTrials P H K refMsg encodingAttemptLimit 0 sel K := by
  rw [selTrials_self P f H hf K hm _ _ hsel]
  rfl

/-- **An encoding match is an Enc hit of the memory after the trials.** -/
theorem encTgt_of_match_selTrials (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (K : OtsKey) {refMsg : HashInput} (hm : refMsg.length = hashBytes) {sel : SelMem}
    (hsel : sel K = none) (trace : List HashInput)
    (h : ReferenceChoice.EncodingMatch f P K.1 K.2.1 K.2.2 refMsg trace) :
    ∃ x ∈ trace, H (address x) ∈
      encTgt P (selTrials P H K refMsg encodingAttemptLimit 0 sel) (address x) :=
  encTgt_of_match P f H hf _ K refMsg hm (honestSel_eq_selTrials P f H hf K hm hsel).symm trace h

end leanSphincs.QuantumGame.Qrom.Assembly

end
