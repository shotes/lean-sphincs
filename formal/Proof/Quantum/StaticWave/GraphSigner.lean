module

public import Proof.GraphView.Signer
public import Proof.Quantum.Stopped.ConcreteSign

@[expose] public section

/-!
# The truncated signer assembled from graph labels

The analysis signer `Truncation.signWith wcut L` of an honest key whose root is the graph root
`data.root` is, under a fixed Keccak-256 table `f`, the graph-assembled signer `graphSign`:

* the randomizer scan is the stopped search `grindR` over the `L` bases from the base randomizer,
  each read as its digest call (`scanTranscript`); an exhausted window is `none`;
* at the accepted randomizer, every layer runs the counter search `Prefix.firstEncoding … wcut 0`
  on the message the graph data fixes (`PublicData.keyMessage`); if any layer fails the result is
  `none` (`allSome` over all layers);
* otherwise the signature is assembled from the graph data and the coordinate table only
  (`assembledFors`, `layerSignatures`, `assembledValues`), with no tree or chain hash.

The only invariants used are `GraphView.DataCorrect` and `GraphView.CoordinatesCorrect`; no good
table or good key is assumed. With `wcut = encodingAttemptLimit` the assembly is
`GraphView.assembled` (`assembledWith_limit`).
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Security Security.GraphView Concrete Completeness Prefix Stopped Security.Graph
  Security.PrunedGraph

variable [Params] [ShakeTable]

attribute [local irreducible] firstEncoding encodingAttemptLimit Seeded.forsKey Seeded.forsOpen
  Seeded.treePath Seeded.layerPath Seeded.treeNodes chainWalk sequenceFin encode

/-! ### The assembly -/

/-- The counter searches of all layers of an index, each stopped after `wcut` counters, on the
messages the graph data fixes. `none` as soon as one layer finds no counter. -/
noncomputable def encodingsWith (wcut : ℕ) (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (index : Index) : Option (Layer → Counter × Encoding) :=
  allSome fun lay => firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) wcut 0

/-- `GraphView.assembled` with the counter searches stopped after `wcut` counters. -/
noncomputable def assembledWith (wcut : ℕ) (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message) (randomness : Randomness) :
    Option Signature :=
  let digest := evalWithAnswerFn f (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  let index := digestIndex digest
  (encodingsWith wcut f parameter data index).map fun found =>
    ⟨randomness, assembledFors data table index (digestLeaves digest),
      layerSignatures data index found (assembledValues table index found)⟩

theorem assembledWith_limit (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) :
    assembledWith encodingAttemptLimit f parameter data table = assembled f parameter data table :=
  rfl

/-! ### The scan -/

/-- The stopped randomizer scan of `L` bases from `b`: every visited base with its digest answer,
up to and including the first landing one (or the last rejection on exhaustion). -/
def scanTranscript (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (root : Digest)
    (message : Message) (b : Base) (L : ℕ) : List (Base × HashOutput) :=
  grindR digestLands (fun b => hashRead f (digestAddr parameter root message b)) (window id b L)

/-- **The graph-assembled signer.** The accepted base of the stopped scan, then the assembly at it;
`none` on an exhausted window or a layer without a counter among its first `wcut`. -/
noncomputable def graphSign (wcut L : ℕ) (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (b : Base) (message : Message) :
    Option Signature :=
  (accepted digestLands (scanTranscript f parameter data.root message b L)).bind fun cell =>
    assembledWith wcut f parameter data table message (toRand cell.1)

/-- At `L = 1` the stopped scan is the single digest call of its base. -/
theorem accepted_scanTranscript_one (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (b : Base) :
    accepted digestLands (scanTranscript f parameter root message b 1) =
      if digestLands (hashRead f (digestAddr parameter root message b)) then
        some (b, hashRead f (digestAddr parameter root message b)) else none := by
  rw [scanTranscript, grindR_window_one]
  simp only [accepted, id]

/-- At `L = 1` the graph signer assembles at its base if the base lands, and fails otherwise. -/
theorem graphSign_one (wcut : ℕ) (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (b : Base) (message : Message) :
    graphSign wcut 1 f parameter data table b message =
      if digestLands (hashRead f (digestAddr parameter data.root message b)) then
        assembledWith wcut f parameter data table message (toRand b) else none := by
  rw [graphSign, accepted_scanTranscript_one]
  split <;> rfl

/-- The scan of the signer from `toRand b` returns the accepted base of the stopped scan. -/
theorem eval_signDigestLoop_scan (f : QueryImpl HashSpec Id) (secretKey : Seeded.SecretKey)
    (message : Message) (L : ℕ) (b : Base) :
    (evalWithAnswerFn f (Seeded.signDigestLoop secretKey message L (toRand b)
        : OracleComp HashSpec (Option (Randomness × Index)))).map Prod.fst =
      (accepted digestLands (scanTranscript f secretKey.parameter secretKey.root message b L)).map
        fun cell => toRand cell.1 := by
  rw [eval_signDigestLoop_find, scanTranscript, accepted_grindR_window, Option.map_map,
    Option.map_map]
  simp only [Function.comp_def, digestAddr, id, toRand_add_ofNat]

/-! ### The truncated signer is the assembly -/

theorem eval_signLayerWith_assembled (wcut : ℕ) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (root : Digest) (prf : HashOutput)
    (index : Index) (hland : Landed index) (lay : Layer) :
    evalWithAnswerFn f (Quantum.Truncation.signLayerWith wcut
      (Completeness.honestKey f seed parameter root prf) index lay :
        OracleComp HashSpec (Option (LayerSignature lay))) =
    (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) wcut 0).map
      fun pair => (⟨pair.1, fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay)
        chain (pair.2 chain)), data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩ :
          LayerSignature lay) := by
  have hactive : KeyActive lay (treeIndexAt index lay) (leafIndexAt index lay) :=
    ⟨index, hland, rfl, rfl⟩
  have hchains (word : Encoding) :
      (fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain (word chain))) =
      (fun chain => evalWithAnswerFn f (chainWalk parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) chain 0 (word chain).val
          (Completeness.otsSecret f parameter lay (treeIndexAt index lay) (leafIndexAt index lay) seed chain) :
            OracleComp HashSpec Digest)) := by
    funext chain
    exact htable.1 _ _ _ hactive chain (word chain)
  have hpath : evalWithAnswerFn f (Seeded.layerPath (Completeness.honestKey f seed parameter root prf) lay
      (treeIndexAt index lay) (leafIndexAt index lay) :
        OracleComp HashSpec (Fin (layerHeight lay) → Digest)) =
      evalWithAnswerFn f (Seeded.treePath parameter lay (treeIndexAt index lay) seed
        (leafIndexAt index lay) : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) :=
    Completeness.eval_layerPath f _ (Completeness.keptCorrect_honestKey f seed parameter root prf)
      index hland lay
  simp only [Quantum.Truncation.signLayerWith, Seeded.layerMessage, evalWithAnswerFn_bind,
    otsSignFrom_eq_firstEncoding, ← hdata.keyMessage lay _ _ hactive, hdata.treePath _ _ _ hactive,
    hchains]
  cases firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) wcut 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure, evalWithAnswerFn_bind,
      derivedSecrets, Completeness.otsSecret, hpath]

/-- The part of the truncated signer after a landing randomizer is the assembly. -/
theorem eval_finishWith_assembled (wcut : ℕ) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (prf : HashOutput)
    (message : Message) (randomness : Randomness)
    (hland : Landed (digestIndex (evalWithAnswerFn f
      (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest)))) :
    evalWithAnswerFn f (do
      let digest ← messageDigest parameter data.root message randomness
      let index := digestIndex digest
      let opening ← Seeded.forsOpen parameter index (digestLeaves digest) seed
      let some layers ← sequenceLayers (fun lay => Quantum.Truncation.signLayerWith wcut
          (Completeness.honestKey f seed parameter data.root prf) index lay) | return none
      return some ⟨randomness, opening, layers⟩ : OracleComp HashSpec (Option Signature)) =
      assembledWith wcut f parameter data table message randomness := by
  simp only [assembledWith, evalWithAnswerFn_bind, sequenceLayers,
    Completeness.eval_sequenceDep,
    eval_signLayerWith_assembled wcut f parameter seed data table hdata htable _ _ _ hland,
    Completeness.allSome_map, eval_forsOpen_assembled f parameter seed data table hdata htable,
    encodingsWith]
  cases allSome fun lay : Layer => firstEncoding f parameter lay
      (treeIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (leafIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (data.keyMessage lay _ _) wcut 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure]
  rfl

/-- The truncated signer: the scan of `L` randomizers from the base, then the assembly at the
returned randomizer. -/
theorem eval_signWith_bind (wcut L : ℕ) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (prf : HashOutput) (message : Message) :
    evalWithAnswerFn f (Quantum.Truncation.signWith wcut L
      (Completeness.honestKey f seed parameter data.root prf) message :
        OracleComp HashSpec (Option Signature)) =
      (evalWithAnswerFn f (Seeded.signDigestLoop (Completeness.honestKey f seed parameter data.root prf)
        message L (evalWithAnswerFn f (deriveRandomizer prf parameter message :
          OracleComp HashSpec Randomness)) : OracleComp HashSpec (Option (Randomness × Index)))).bind
        fun found => assembledWith wcut f parameter data table message found.1 := by
  unfold Quantum.Truncation.signWith
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  rcases hloop : evalWithAnswerFn f (Seeded.signDigestLoop
      (Completeness.honestKey f seed parameter data.root prf) message L
      (evalWithAnswerFn f (deriveRandomizer prf parameter message : OracleComp HashSpec Randomness)) :
        OracleComp HashSpec (Option (Randomness × Index))) with _ | ⟨r, i⟩
  · rfl
  · have hland := Completeness.signDigestLoop_spec f _ message _ _ hloop
    exact eval_finishWith_assembled wcut f parameter seed data table hdata htable prf message r hland

/-- **The truncated signer is the graph-assembled signer.** For any honest key whose root is the
graph root, under the two graph invariants. -/
theorem eval_signWith_graphSign (wcut L : ℕ) (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (prf : HashOutput) (message : Message) :
    evalWithAnswerFn f (Quantum.Truncation.signWith wcut L
      (Completeness.honestKey f seed parameter data.root prf) message :
        OracleComp HashSpec (Option Signature)) =
      graphSign wcut L f parameter data table
        (ofRand (evalWithAnswerFn f (deriveRandomizer prf parameter message :
          OracleComp HashSpec Randomness))) message := by
  have hscan := eval_signDigestLoop_scan f (Completeness.honestKey f seed parameter data.root prf)
    message L (ofRand (evalWithAnswerFn f (deriveRandomizer prf parameter message :
      OracleComp HashSpec Randomness)))
  rw [toRand_ofRand] at hscan
  rw [eval_signWith_bind wcut L f parameter seed data table hdata htable, graphSign]
  generalize evalWithAnswerFn f (Seeded.signDigestLoop (Completeness.honestKey f seed parameter data.root prf)
      message L (evalWithAnswerFn f (deriveRandomizer prf parameter message :
        OracleComp HashSpec Randomness)) : OracleComp HashSpec (Option (Randomness × Index))) = loop at hscan ⊢
  generalize accepted digestLands (scanTranscript f parameter data.root message _ L) = acc at hscan ⊢
  rcases loop with _ | ⟨r, i⟩ <;> rcases acc with _ | ⟨b, y⟩
  · rfl
  · cases hscan
  · cases hscan
  · simp only [Option.map_some, Option.some.injEq] at hscan
    simp only [Option.bind_some, hscan]

end leanSphincs.QuantumGame.StaticWave.GraphSigner
