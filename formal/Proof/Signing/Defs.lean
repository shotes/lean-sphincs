module

public import Proof.Rpm.Bridge
public import Proof.Rpm.Cost
public import Proof.Scheme.Counter
public import Proof.Scheme.Encoding
public import Model.Costs

@[expose] public section

/-! The cost of one signature in the random-oracle model: the definitions. The two random oracles
answer the signer's hash calls; a run counts its permutation cost and its search queries, and a
potential bounds the mean of `z ^ searches`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The permutation calls of a hash call of the scheme. -/
abbrev weight : TwoHash.Domain → ℕ := hashPermutationCost ShakeRead.bytes

/-- The cache of the two random oracles. -/
abbrev Cache := QueryCache (RoSpec HashOutput ShakeOutput)

/-! ### Classes of Keccak-256 inputs -/

/-- The inputs of the tweakable hashes other than the encoding, on whole hash values. -/
def tweakClass : Set HashInput :=
  {x | ∃ (P : PublicParameter) (d : HashDomain) (p : HashInput) (k : ℕ),
    (∀ lay tree leaf, d ≠ .encoding lay tree leaf) ∧ p.length = hashBytes * k ∧
      x = tweakableHashInput P d p}

def randomizerClass : Set HashInput :=
  {x | ∃ (prf : HashOutput) (P : PublicParameter) (m : Message), x = randomizerHashInput prf P m}

def digestClass : Set HashInput :=
  {x | ∃ (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness),
    x = messageDigestInput P root m R}

/-- The encoding inputs of a layer, on a message of one hash value. -/
def encodingClass (lay : Layer) : Set HashInput :=
  {x | ∃ (P : PublicParameter) (tree : TreeIndex) (leaf : LeafIndex) (msg : HashInput) (c : Counter),
    msg.length = hashBytes ∧ x = tweakableHashInput P (.encoding lay tree leaf) (msg ++ bytesBE 4 c)}

/-- The inputs of the two searches: the digest's and the encodings'. -/
def searchClass : Set HashInput := digestClass ∪ ⋃ lay : Layer, encodingClass lay

/-- The inputs cached before the randomizer search. -/
def baseClass : Set HashInput := tweakClass ∪ randomizerClass

/-- The inputs cached before layer `i` is signed. -/
def stageClass (i : ℕ) : Set HashInput :=
  baseClass ∪ digestClass ∪ ⋃ lay : Layer, ⋃ (_ : lay.val < i), encodingClass lay

/-- Every Keccak-256 input that `oa` queries, on every path, is in `A`. -/
def AllIn (A : Set HashInput) {α : Type} (oa : OracleComp TwoHash α) : Prop :=
  IsQueryBound oa () (fun t _ ↦ match t with | .inl x => x ∈ A | .inr _ => True) (fun _ b ↦ b)

/-! ### Runs with the two random oracles -/

attribute [local instance] Classical.propDecidable in
/-- One for a search query, none for another. -/
noncomputable def searchWeight : TwoHash.Domain → ℕ
  | .inl x => if x ∈ searchClass then 1 else 0
  | .inr _ => 0

/-- The scheme's hash calls answered by the two random oracles, from a cache. -/
noncomputable def roRun {α : Type} (oa : OracleComp TwoHash α) (c : Cache) : ProbComp (α × Cache) :=
  (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
    (simulateQ (hashW shakeXofReading.cut) oa)).run c

/-- A run with its search queries (`.1.1.2`) and its permutation cost (`.1.2`). -/
noncomputable def run {α : Type} (oa : OracleComp TwoHash α) (c : Cache) :
    ProbComp (((α × ℕ) × ℕ) × Cache) :=
  roRun (withQueryCost weight (withQueryCost searchWeight oa)) c

/-- The Keccak-256 inputs of a cache are in `C`. -/
def KeysIn (C : Set HashInput) (c : Cache) : Prop :=
  ∀ x : HashInput, c (Sum.inl x) ≠ none → x ∈ C

/-- `Pot z φ C C' oa B M`: from a cache with keys in `C`, a run of `oa` ends with keys in `C'`, costs at
most `B` plus its search queries, and the mean of `z ^ searches * φ result` is at most `M`. -/
def Pot (z : ℝ≥0∞) {α : Type} (φ : α → ℝ≥0∞) (C C' : Set HashInput) (oa : OracleComp TwoHash α)
    (B : ℕ) (M : ℝ≥0∞) : Prop :=
  ∀ c : Cache, KeysIn C c →
    (∀ o ∈ support (run oa c), KeysIn C' o.2 ∧ o.1.2 ≤ B + o.1.1.2) ∧
    ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * φ o.1.1.1) ≤ M

/-- The weight of a result: `V` for a failure. -/
noncomputable def pen (V : ℝ≥0∞) {α : Type} : Option α → ℝ≥0∞
  | some _ => 1
  | none => V

/-! ### Searches -/

/-- A search: hash `inputs t` from `t` on, at most `n` times, and stop at the first answer that
`decode` accepts, running `success` on it. -/
def search {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) : ℕ → ℕ → OracleComp TwoHash (Option γ)
  | 0, _ => pure none
  | n + 1, t => do
      let u ← (Concrete.oracleHash (inputs t) : OracleComp TwoHash HashOutput)
      match decode u with
      | some v => some <$> success t v
      | none => search inputs decode success n (t + 1)

/-- The randomizer search's inputs from `R`. -/
def digestInputs (sk : Seeded.SecretKey) (m : Message) (R : Randomness) (t : ℕ) : HashInput :=
  messageDigestInput sk.parameter sk.root m (R + BitVec.ofNat digestBits t)

/-- The index of a digest call, if it is a kept instance. -/
def landDecode (u : HashOutput) : Option Index :=
  if Landed (Concrete.blockIndex u) then some (Concrete.blockIndex u) else none

/-- What the signer does with the encoding of counter `t`: the chain starts and the opened chains. -/
def otsOpen (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (t : ℕ) (encoding : Encoding) :
    OracleComp TwoHash (Counter × (ChainIndex → Digest)) := do
  let secrets ← Seeded.otsSecrets P lay tree leaf seed
  let values ← Concrete.sequenceFin fun chainIdx =>
    Concrete.chainWalk P lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
  return (BitVec.ofNat counterBits t, values)

/-- The share of digests whose index is not a kept instance: `1 - 2^(r - h)`. -/
noncomputable def landFail : ℝ≥0∞ := 1 - ((2 : ℝ≥0∞) ^ (totalHeight - subtreeHeight))⁻¹

/-- The words of 40 digits below 16 with digit sum 375. -/
def codeWords : ℕ := 724418366804487518629039186501598504944906880

/-- The share of hash outputs whose digits do not sum to 375. -/
noncomputable def encodeFail : ℝ≥0∞ := 1 - (codeWords : ℝ≥0∞) / 2 ^ 160

end leanSphincs.Signing
