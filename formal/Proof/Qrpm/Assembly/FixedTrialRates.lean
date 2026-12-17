module

public import Proof.Qrom.Assembly.CommitTrials
public import Proof.Qrpm.Assembly.GraphTarget
public import Proof.Qrpm.Assembly.LoadKeccak

@[expose] public section

/-!
# The one-block rates of the honest WOTS+C trials (QRPM)

For fixed graph data `data : PublicData` and public parameter `P`, every trial
`Commit.keyTrial P data key c` of a key on its graph message is a `66`-byte input, hence a single
Keccak-256 block: its sponge blocks are `[trialRate P data key c]`, the padded block as a rate
(`blocks_keyTrial`, `blocks_trialInput`).

* **Injective first rates** (`trialRate_inj`): below the cutoff `2^19`, trials of distinct
  `(key, c)` have distinct rates (the padding is injective on short inputs, `keyTrial_inj`).
* **Domain separation of the `k` addresses.** No trial rate is the first rate of
  - an `H_msg` input (`120` bytes, one block): `trialRate_ne_hmsg`, `hmIn_fst_ne_trialRate`
    (Keccak padding: distinct lengths below `136` give distinct padded blocks);
  - a structural input of any position, any parameter and any payload (`tweak_head_ne_trial`,
    `slotHead_ne_trial`, `canonical_head_ne_trial`): the first `42` bytes `P ‖ ADRS` carry the
    position's address, never a `WOTS_ENC` one. In particular, at the coordinates `y`, the entering
    rate of the first round of every position (`xpAt_zero_ne_trialRate`, `xp_ne_trialRate`), so
    every rate of a one-block row (`xp_ne_trialRate_of_nBlk`), whether its position is installed
    or external. Later rounds of multi-block rows are masked by the previous output; no claim.
* **The projection** (`spongeHash_keyTrial`, `keccakOf_keyTrial`): against
  `φ = spongePerm (h, k, k') π`, the trial's Keccak-256 is `out256 (ξ + h κ)` with
  `ξ = (π (x, k x)).1` and `κ = (π (x, k x)).2 + k' ξ` at the trial rate `x`
  (`trialXi_eq`, `trialCap_eq`); its truncations are those of that rate (`truncateHash_keyTrial`,
  `tgt160_keccakOf_keyTrial`).
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
  leanSphincs.Security.GraphView Concrete
  leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths GraphTarget
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit (keyTrial keyTrial_length keyTrial_inj)

section rates

variable [Params] (P : PublicParameter) (data : PublicData)

theorem keyTrial_length66 (key : OtsKey) (c : ℕ) : (keyTrial P data key c).length = 66 := by
  rw [keyTrial_length, encLength_eq]

theorem keyTrial_eq (key : OtsKey) (c : ℕ) :
    keyTrial P data key c = tweakableHashInput P (.encoding key.1 key.2.1 key.2.2)
      (data.keyMessage key.1 key.2.1 key.2.2 ++ bytesBE 4 (BitVec.ofNat counterBits c)) :=
  rfl

/-- **The rate of a trial**: its padded (single) block. -/
def trialRate (key : OtsKey) (c : ℕ) : X :=
  blockOf (Keccak.padBlock Keccak.padFirst (keyTrial P data key c))

/-- A trial is one block. -/
theorem blocks_keyTrial (key : OtsKey) (c : ℕ) :
    blocks (keyTrial P data key c) = [trialRate P data key c] := by
  have h : (keyTrial P data key c).length / Keccak.rate = 0 := by
    rw [keyTrial_length66]
    rfl
  rw [blocks, h]
  rfl

theorem head_blocks_keyTrial (key : OtsKey) (c : ℕ) :
    (blocks (keyTrial P data key c)).head? = some (trialRate P data key c) := by
  rw [blocks_keyTrial]
  rfl

theorem blocks_trialInput (i : Index) (l : Layer) (c : ℕ) :
    blocks (trialInput P data i l c).val = [trialRate P data (keyAt i l) c] :=
  blocks_keyTrial P data (keyAt i l) c

/-- **Injective trial rates** below the cutoff. -/
theorem trialRate_inj {key key' : OtsKey} {c c' : ℕ} (hc : c < selectionCutoff)
    (hc' : c' < selectionCutoff) (h : trialRate P data key c = trialRate P data key' c') :
    key = key' ∧ c = c' :=
  keyTrial_inj P data hc hc' (blockOf_padBlock_inj (by rw [keyTrial_length66]; norm_num)
    (by rw [keyTrial_length66]; norm_num) h)

/-! ### Keccak padding: inputs of other lengths -/

/-- A short input of another length has another padded block. -/
theorem trialRate_ne_padded (key : OtsKey) (c : ℕ) {a : List UInt8} (ha : a.length < 136)
    (hne : a.length ≠ 66) : trialRate P data key c ≠ blockOf (Keccak.padBlock Keccak.padFirst a) :=
  fun h ↦ hne (by
    rw [← blockOf_padBlock_inj (by rw [keyTrial_length66]; norm_num) ha h, keyTrial_length66])

theorem head_blocks_short {a : List UInt8} (ha : a.length < 136) :
    (blocks a).head? = some (blockOf (Keccak.padBlock Keccak.padFirst a)) := by
  rw [head_blocks, Quantum.Layout.firstBlock_of_lt ha]

/-- **The first (only) rate of an `H_msg` input is no trial rate.** -/
theorem trialRate_ne_hmsg (key : OtsKey) (c : ℕ) (P' : PublicParameter) (root : Digest)
    (m : Message) (R : Randomness) :
    (blocks (messageDigestInput P' root m R)).head? ≠ some (trialRate P data key c) := by
  rw [head_blocks_short (by rw [length_hmsg]; norm_num)]
  intro h
  exact trialRate_ne_padded P data key c (by rw [length_hmsg]; norm_num)
    (by rw [length_hmsg]; norm_num) (Option.some.inj h).symm

section load

open Model Spec Private Keccak

/-- **The `k` address of an `H_msg` label is no trial rate.** -/
theorem hmIn_fst_ne_trialRate (key : OtsKey) (c : ℕ) {Pb root : Bytes} (hP : Pb.length = N)
    (hr : root.length = N) (a : Load.Lab) : (Load.hmIn Pb root a).1 ≠ trialRate P data key c := by
  rw [Load.hmIn_eq hP hr]
  exact fun h ↦ trialRate_ne_padded P data key c
    (by rw [Stopped.length_addr hP hr]; norm_num) (by rw [Stopped.length_addr hP hr]; norm_num) h.symm

end load

/-! ### Addresses: structural first blocks -/

/-- **The first block of a structural input is no trial rate**, for every position, parameter and
payload: the address fields in the first `42` bytes differ. -/
theorem tweak_head_ne_trial (key : OtsKey) (c : ℕ) (P' : PublicParameter) (s : Position)
    (pl : HashInput) :
    (blocks (tweakableHashInput P' s.domain pl)).head? ≠ some (trialRate P data key c) := by
  intro h
  rw [← head_blocks_keyTrial, keyTrial_eq] at h
  have hd := hashFields_injective (Position.domain_inRange s) (by trivial) (tweak_head_inj h).1
  cases s <;> simp only [Position.domain, reduceCtorEq] at hd

theorem slotHead_ne_trial (key : OtsKey) (c : ℕ) {s : Position} {b : X} (hs : SlotHead s b) :
    b ≠ trialRate P data key c := by
  rintro rfl
  obtain ⟨P', pl, -, hp⟩ := hs
  exact tweak_head_ne_trial P data key c P' s pl hp

/-- At any material and labels (installed or not). -/
theorem canonical_head_ne_trial (key : OtsKey) (c : ℕ) (P' : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets) (s : Position)
    (v : CanonicalGraphLabels) :
    (blocks (canonicalGraphInput P' ots fts s v)).head? ≠ some (trialRate P data key c) :=
  fun h ↦ slotHead_ne_trial P data key c (slotHead_canonical P' ots fts s v h) rfl

/-- **The entering rate of the first round of every position is no trial rate.** -/
theorem xpAt_zero_ne_trialRate (M : Mat) (y : Round → X) (s : Position) (key : OtsKey) (c : ℕ) :
    xpAt M y s 0 ≠ trialRate P data key c :=
  slotHead_ne_trial P data key c (slotHead_canonical M.P M.ots M.fts s (lab M y) (head?_bl M y s))

theorem xp_ne_trialRate (M : Mat) (y : Round → X) {r : Round} (hr : r.1.2.val = 0) (key : OtsKey)
    (c : ℕ) : xp M y r ≠ trialRate P data key c := by
  unfold xp
  rw [hr]
  exact xpAt_zero_ne_trialRate P data M y r.1.1 key c

/-- **Every row of a one-block position is no trial rate.** -/
theorem xp_ne_trialRate_of_nBlk (M : Mat) (y : Round → X) {r : Round} (hr : nBlk r.1.1 = 1)
    (key : OtsKey) (c : ℕ) : xp M y r ≠ trialRate P data key c :=
  xp_ne_trialRate P data M y (by have := r.2; omega) key c

/-! ### The projection -/

variable (π : Equiv.Perm (X × Z)) (k k' : X → Z)

/-- The rate after `π` of a trial's round: the `k'` cell. -/
def trialXi (key : OtsKey) (c : ℕ) : X := (mid π k (trialRate P data key c, 0)).1

/-- The capacity after a trial's round: the `h` cell. -/
def trialCap (key : OtsKey) (c : ℕ) : Z := cap π k k' (trialRate P data key c, 0)

theorem trialXi_eq (key : OtsKey) (c : ℕ) :
    trialXi P data π k key c = (π (trialRate P data key c, k (trialRate P data key c))).1 := by
  simp only [trialXi, mid, zero_add]

theorem trialCap_eq (key : OtsKey) (c : ℕ) :
    trialCap P data π k k' key c =
      (π (trialRate P data key c, k (trialRate P data key c))).2 + k' (trialXi P data π k key c) := by
  simp only [trialCap, trialXi, cap, mid, zero_add]

/-- **The sponge on a trial**: the `k'`-cell's rate plus `h` at the `h` cell. -/
theorem spongeHash_keyTrial (h : Z → X) (key : OtsKey) (c : ℕ) :
    spongeHash (spongePerm (h, k, k') π) (blocks (keyTrial P data key c)) =
      trialXi P data π k key c + h (trialCap P data π k k' key c) := by
  rw [blocks_keyTrial]
  show (spongePerm (h, k, k') π ((0 : X) + trialRate P data key c, (0 : Z))).1 = _
  rw [zero_add, spongePerm_eq]
  rfl

/-- **The actual Keccak-256 of a trial is the projection of `ξ + h κ`.** -/
theorem keccakOf_keyTrial (h : Z → X) (key : OtsKey) (c : ℕ) :
    Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π)) (keyTrial P data key c) =
      out256 (trialXi P data π k key c + h (trialCap P data π k k' key c)) := by
  rw [show Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π)) (keyTrial P data key c) =
      spongeKeccak (spongePerm (h, k, k') π) (keyTrial P data key c) from keccakOf_sigmaOf _ _,
    spongeKeccak, spongeHash_keyTrial]

theorem keccakOf_trialInput (h : Z → X) (i : Index) (l : Layer) (c : ℕ) :
    Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π)) (trialInput P data i l c).val =
      out256 (trialXi P data π k (keyAt i l) c + h (trialCap P data π k k' (keyAt i l) c)) :=
  keccakOf_keyTrial P data π k k' h (keyAt i l) c

theorem truncateHash_keyTrial (h : Z → X) (key : OtsKey) (c : ℕ) :
    truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π)) (keyTrial P data key c)) =
      truncateHash (out256 (trialXi P data π k key c + h (trialCap P data π k k' key c))) := by
  rw [keccakOf_keyTrial]

theorem tgt160_keccakOf_keyTrial (h : Z → X) (key : OtsKey) (c : ℕ) :
    tgt160 (Spec.keccakOf (Core.toKeccak (spongePerm (h, k, k') π)) (keyTrial P data key c)) =
      truncate160 (trialXi P data π k key c + h (trialCap P data π k k' key c)) := by
  rw [keccakOf_keyTrial]
  exact truncate_out256 _

/-- The trial's `(ξ, κ)` determine its rate (`π` and `x ↦ (x, k x)` are injective). -/
theorem trialRate_eq_of_xi_cap {key key' : OtsKey} {c c' : ℕ}
    (hx : trialXi P data π k key c = trialXi P data π k key' c')
    (hz : trialCap P data π k k' key c = trialCap P data π k k' key' c') :
    trialRate P data key c = trialRate P data key' c' := by
  rw [trialCap_eq, trialCap_eq, hx, add_left_inj] at hz
  rw [trialXi_eq, trialXi_eq] at hx
  exact congrArg Prod.fst (π.injective (Prod.ext hx hz))

end rates

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
