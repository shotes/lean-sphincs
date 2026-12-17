module

public import Proof.Quantum.StaticWave.GraphSigner
public import Proof.Quantum.StaticWave.Classified
public import Proof.Qrom.Assembly.GraphSign

@[expose] public section

/-!
# The capped private signer is the graph-assembled signer

`StaticWave.capped p G P T R` signs with the analysis signer (`2^19` counters per WOTS+C key,
`scanCutoff p` randomizers) under the private table `keccakTable (withBases G R)`. For any graph data
`data` and coordinate table `table` satisfying `GraphView.DataCorrect` and
`GraphView.CoordinatesCorrect` at that table, the parameter `parT` and the seed `privSeed`, its
answer to a request `m` is the encoding of `graphSign`:

* the base randomizer is the private base `R m` itself (`baseOf_withBases`);
* the randomizer scan is `grindR` over the `scanCutoff p` bases from `R m`, read as digest calls;
* every layer runs `Prefix.firstEncoding … (2^19) 0` on the message the graph data fixes;
* the signature is assembled from `data` and `table` alone.

The result is `none` exactly when the scan exhausts its window or some layer finds no counter.
No good table, good key or window condition is assumed. `capped_sign_standard` and
`capped_sign_automated` state both profiles; at the automated profile every index lands, so the
signature is assembled at `R m` directly.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Stopped Wots Concrete Security Security.GraphView leanSphincs.Quantum

/-! ### The base randomizer -/

section Base

variable [Params]

theorem truncateHashBE_eq_take (o : BitVec (8 * 32)) :
    truncateHashBE o = BitVec.ofNat digestBits (Spec.toNat ((bytesLE 32 o).take 20)) := by
  rw [sign_toNat_take, sign_length_bytesLE, sign_toNat_bytesLE32]
  have hp : (256 : ℕ) ^ (32 - 20) = 2 ^ (hashOutputBits - digestBits) := by
    rw [digestBits_eq, show hashOutputBits = 256 from rfl]
    norm_num
  rw [hp]
  unfold truncateHashBE TargetSum.outputValue
  rfl

theorem randomizerHashInput_drop (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    (randomizerHashInput prf parameter message).drop 72 = bytesLE 40 message := by
  rw [randomizerHashInput, framedMessage, ← List.append_assoc]
  exact List.drop_left' (by simp [bytesLE, hashBytes_eq, messageContext, seedTag])

/-- **The base randomizer is the private base.** Under the private table, the randomizer call of
any key on a request returns the base `R m` of that request. -/
theorem baseOf_withBases (G : Hash) (R : Bases) (prf : HashOutput) (parameter : PublicParameter)
    (m : Req) :
    evalWithAnswerFn (keccakTable (withBases G R)) (deriveRandomizer prf parameter (decMessage m) :
      OracleComp HashSpec Randomness) = toRand (Stopped.base (R m)) := by
  have hx : (randomizerHashInput prf parameter (decMessage m)).length = 112 := by
    rw [randomizerHashInput_length, hashBytes_eq]
  have hv : vec ((randomizerHashInput prf parameter (decMessage m)).drop 72)
      (by rw [List.length_drop, hx]; rfl) = m :=
    Vector.toList_inj.mp (by rw [vec_toList, randomizerHashInput_drop]; exact encMessage_decMessage m)
  have hk : keccakTable (withBases G R) (randomizerHashInput prf parameter (decMessage m)) =
      ofBytesLE 32 ((R m).toList ++ List.replicate 12 0) := by
    show ofBytesLE 32 (withBases G R _) = _
    rw [withBases, dite_eq_left hx, hv]
  simp only [deriveRandomizer, evalWithAnswerFn_bind, Completeness.eval_oracleHash,
    evalWithAnswerFn_pure]
  rw [hk, truncateHashBE_eq_take, bytesLE_ofBytesLE (by simp),
    List.take_left' Vector.length_toList]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, toRand, BitVec.toNat_cast, base_toNat, digestBits_eq]
  exact Nat.mod_eq_of_lt (toNat_word (R m))

end Base

/-! ### The capped signer -/

variable (p : Profile) (G : Hash) (P : Word) (T : Table) (R : Bases)

/-- The typed key of the private signer is the honest key at the root of the top tree. -/
theorem typedKey_eq :
    typedKey p G P T R =
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      Completeness.honestKey (keccakTable (withBases G R)) privSeed
        (Qrom.Graph.parT (shakeTable P T) privSeed)
        (evalWithAnswerFn (keccakTable (withBases G R)) (Seeded.treeRoot
          (Qrom.Graph.parT (shakeTable P T) privSeed) topLayer rootTree privSeed :
            OracleComp HashSpec Digest))
        (Qrom.Graph.prfT (shakeTable P T) privSeed) :=
  letI := p.params
  Qrom.Graph.fixedKeys_snd (shakeTable P T) privSeed (keccakTable (withBases G R))

/-- **The capped signer is the graph-assembled signer.** Under the graph invariants at the private
table, the answer to `m` is the encoded `graphSign` with `2^19` counters per key and `scanCutoff p`
randomizers from the private base `R m`. -/
theorem capped_sign_eq_graphSign
    (data : letI := p.params; PublicData) (table : letI := p.params; HiddenGraph.Table)
    (hdata : letI := p.params; letI : ShakeTable := ⟨shakeTable P T⟩
      DataCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed) privSeed
        data)
    (htable : letI := p.params; letI : ShakeTable := ⟨shakeTable P T⟩
      CoordinatesCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed)
        privSeed table)
    (m : Req) :
    (capped p G P T R).sign m =
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (graphSign (2 ^ 19) (Truncation.scanCutoff p) (keccakTable (withBases G R))
        (Qrom.Graph.parT (shakeTable P T) privSeed) data table (Stopped.base (R m))
          (decMessage m)).map encSignature := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  change (evalWithAnswerFn (keccakTable (withBases G R)) (Truncation.signWith (2 ^ 19)
    (Truncation.scanCutoff p) (typedKey p G P T R) (decMessage m)
      : OracleComp HashSpec (Option Signature))).map encSignature = _
  rw [typedKey_eq, ← hdata.root, eval_signWith_graphSign _ _ _ _ _ data table hdata htable,
    baseOf_withBases, ofRand_toRand]

/-- The capped game is the private game whose signer is the encoded graph-assembled signer. -/
theorem capped_eq_graph
    (data : letI := p.params; PublicData) (table : letI := p.params; HiddenGraph.Table)
    (hdata : letI := p.params; letI : ShakeTable := ⟨shakeTable P T⟩
      DataCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed) privSeed
        data)
    (htable : letI := p.params; letI : ShakeTable := ⟨shakeTable P T⟩
      CoordinatesCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed)
        privSeed table) :
    capped p G P T R =
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      { detached p G P T R with sign := fun m ↦ Option.map encSignature (graphSign (2 ^ 19)
          (Truncation.scanCutoff p) (keccakTable (withBases G R))
          (Qrom.Graph.parT (shakeTable P T) privSeed) data table (Stopped.base (R m))
            (decMessage m)) } :=
  congrArg (fun s ↦ { detached p G P T R with sign := s })
    (funext fun m ↦ capped_sign_eq_graphSign p G P T R data table hdata htable m)

/-- **Standard profile.** `2^20` randomizers from `R m`, `2^19` counters per key. -/
theorem capped_sign_standard
    (data : letI := Profile.standard.params; PublicData)
    (table : letI := Profile.standard.params; HiddenGraph.Table)
    (hdata : letI := Profile.standard.params; letI : ShakeTable := ⟨shakeTable P T⟩
      DataCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed) privSeed
        data)
    (htable : letI := Profile.standard.params; letI : ShakeTable := ⟨shakeTable P T⟩
      CoordinatesCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed)
        privSeed table)
    (m : Req) :
    (capped .standard G P T R).sign m =
      letI := Profile.standard.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (graphSign (2 ^ 19) (2 ^ 20) (keccakTable (withBases G R))
        (Qrom.Graph.parT (shakeTable P T) privSeed) data table (Stopped.base (R m))
          (decMessage m)).map encSignature :=
  capped_sign_eq_graphSign .standard G P T R data table hdata htable m

/-- **Automated profile.** Every index lands, so the one-randomizer scan accepts `R m` and the
signature is the assembly at `R m`: `none` exactly when some layer finds no counter among its first
`2^19`. -/
theorem capped_sign_automated
    (data : letI := Profile.automated.params; PublicData)
    (table : letI := Profile.automated.params; HiddenGraph.Table)
    (hdata : letI := Profile.automated.params; letI : ShakeTable := ⟨shakeTable P T⟩
      DataCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed) privSeed
        data)
    (htable : letI := Profile.automated.params; letI : ShakeTable := ⟨shakeTable P T⟩
      CoordinatesCorrect (keccakTable (withBases G R)) (Qrom.Graph.parT (shakeTable P T) privSeed)
        privSeed table)
    (m : Req) :
    (capped .automated G P T R).sign m =
      letI := Profile.automated.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (assembledWith (2 ^ 19) (keccakTable (withBases G R))
        (Qrom.Graph.parT (shakeTable P T) privSeed) data table (decMessage m)
          (toRand (Stopped.base (R m)))).map encSignature := by
  let _ := Profile.automated.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  rw [capped_sign_eq_graphSign .automated G P T R data table hdata htable m]
  change Option.map encSignature (graphSign (2 ^ 19) 1 _ _ data table _ _) = _
  have hl : ∀ y, digestLands y = true := fun y ↦
    decide_eq_true (@Truncation.landed_of_full Profile.automated.params (by decide) _)
  simp only [graphSign_one, hl, ↓reduceIte]

end leanSphincs.QuantumGame.StaticWave.GraphSigner
