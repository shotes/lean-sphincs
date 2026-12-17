module

public import Proof.Quantum.StaticWave.GraphSignerCapped

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Stopped Wots Concrete Completeness Security Security.GraphView leanSphincs.Quantum
  Security.Graph Security.PrunedGraph

section hash

variable [Params] (G : Hash) (R : Bases) (P : PublicParameter)

theorem digest_public (root : Digest) (m : Message) (r : Randomness) :
    keccakTable (withBases G R) (messageDigestInput P root m r) =
      keccakTable G (messageDigestInput P root m r) := by
  have hl := messageDigestInput_length' P root m r
  rw [hashBytes_eq] at hl
  exact keccakTable_withBases G R (by omega)

theorem counter_public (l : Layer) (t : TreeIndex) (a : LeafIndex) {msg : HashInput}
    (hm : msg.length = 20) : ∀ n c,
      Prefix.firstEncoding (keccakTable (withBases G R)) P l t a msg n c =
      Prefix.firstEncoding (keccakTable G) P l t a msg n c
  | 0, _ => rfl
  | n+1, c => by
    have e : evalWithAnswerFn (keccakTable (withBases G R))
        (encode P l t a msg (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) =
        evalWithAnswerFn (keccakTable G)
          (encode P l t a msg (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) := by
      simp only [encode, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure]
      rw [keccakTable_withBases G R (by
        rw [tweakableHashInput_length', hashBytes_eq, List.length_append, hm,
          bytesBE_length 4 (BitVec.ofNat counterBits c)]
        decide)]
    simp only [Prefix.firstEncoding, e, counter_public l t a hm n (c+1)]

/-- After the private start, only public digest and encoding queries remain. This holds on
exhaustion of either window and makes no statement about a public PRF value. -/
theorem graphSign_public (data : PublicData) (table : HiddenGraph.Table) (w L : ℕ)
    (b : Base) (m : Message) :
    graphSign w L (keccakTable (withBases G R)) P data table b m =
      graphSign w L (keccakTable G) P data table b m := by
  have hd (r : Randomness) : evalWithAnswerFn (keccakTable (withBases G R))
      (messageDigest P data.root m r : OracleComp HashSpec MessageDigest) =
      evalWithAnswerFn (keccakTable G) (messageDigest P data.root m r : OracleComp HashSpec _) := by
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
      eval_oracleHash, evalWithAnswerFn_pure, digest_public]
  have hk : ∀ (l : Layer) (t : TreeIndex) (a : LeafIndex) n c,
      Prefix.firstEncoding (keccakTable (withBases G R)) P l t a (data.keyMessage l t a) n c =
        Prefix.firstEncoding (keccakTable G) P l t a (data.keyMessage l t a) n c :=
    fun l t a ↦ counter_public G R P l t a (Qrom.Graph.keyMessage_length data l t a)
  simp only [graphSign, scanTranscript, hashRead, digestAddr, digest_public, assembledWith,
    hd, encodingsWith, hk]

end hash

variable (p : Profile) (P : Word) (T : Table) (R : Bases)

/-- Both primitive models use the same signer on a table of graph labels. -/
noncomputable def fromLabels (G : Hash) (Y : @CanonicalGraphLabels p.params) (m : Req) : Resp :=
  letI := p.params
  (graphSign (2 ^ 19) (Truncation.scanCutoff p) (keccakTable G)
    (Qrom.Graph.parT (shakeTable P T) privSeed) (publicData Y)
    (HiddenGraph.coordinates (Qrom.Graph.otsT (shakeTable P T) privSeed)
      (Qrom.Graph.ftsT (shakeTable P T) privSeed) Y) (base (R m)) (decMessage m)).map encSignature

theorem capped_from_table (H : Qrom.Digests) :
    (capped p (Qrom.publicH H) P T R).sign =
      letI := p.params
      fromLabels p P T R (Qrom.publicH H) (Qrom.Graph.labelsT (shakeTable P T) privSeed H) := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  funext m
  have he := Qrom.Graph.keccakOf_input H R (Qrom.Graph.parT (shakeTable P T) privSeed)
    (Qrom.Graph.otsT (shakeTable P T) privSeed) (Qrom.Graph.ftsT (shakeTable P T) privSeed)
    (Qrom.Graph.surT (shakeTable P T) privSeed)
  rw [capped_sign_eq_graphSign _ _ _ _ _ _ _
    (Qrom.Graph.dataCorrect_tab (shakeTable P T) privSeed _ H he)
    (Qrom.Graph.coordinatesCorrect_tab (shakeTable P T) privSeed _ H he), graphSign_public]
  rfl

end leanSphincs.QuantumGame.StaticWave.GraphSigner
