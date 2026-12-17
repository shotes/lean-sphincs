module

public import Proof.Qrpm.Assembly.Book
public import Proof.Qrom.Assembly.PageJudge

@[expose] public section

/-!
# The transcript facts of the QRPM journal

At the private game's Keccak-256 `keyF π t0 R` of the actual total table
`t0 = total π p P T y f D₀`, its key `pkF` (`fixedKeys`, as in `StaticWave.classified`) and the
typed transcript `trB l` of the log (`StaticWave.classified`'s), under the journal hypotheses of
`Book.log_sign`:

* `pk_spec`: the key's parameter and root are the material's and the graph data's;
* `kept_dominates`: the transcript's disclosed leaves land and are kept leaves of `j.seen`;
* `visited_signed`: a visited typed pair whose digest lands is a signed pair of the transcript;
* `sel_eq`: the honest selection memory of every active key is the static one.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit Security.QuantumClassification SignatureWitness
open OracleComp OracleSpec

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)

/-- The private game's Keccak-256 at a total table. -/
noncomputable abbrev keyF (t0 : SpongeKeys X Z) (R : Bases) : QueryImpl HashSpec Id :=
  Wots.keccakTable (withBases (hashAt π t0) R)

/-- The private game's public key at a total table. -/
noncomputable abbrev pkF (t0 : SpongeKeys X Z) (R : Bases) : @PublicKey p.params :=
  letI := p.params
  (fixedKeys (keyF π t0 R) (Wots.shakeTable P T) Wots.privSeed).1

/-- The typed transcript of a log (`StaticWave.classified`'s). -/
noncomputable abbrev trB (l : Log) : @Transcript p.params :=
  letI := p.params
  l.map fun e ↦ (decMessage e.1, e.2.map (decSignature p))

variable {π p P T y} {f : JointKey}
  (hf : Function.Injective (@capAt p.params (material p P T) π y f)) {k k' : X → Z}
  {h : Z → X} {D₀ : DbReg X Z}

include hf in
/-- **The private key's parameter and root** are the material's and the graph data's. -/
theorem pk_spec (R : Bases) :
    letI := p.params
    (pkF π p P T (total π p P T y f D₀) R).parameter = (material p P T).P ∧
      (pkF π p P T (total π p P T y f D₀) R).root = (data p P T y).root := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  have hd := dataCorrect_material p P T π y hf (DbReg.toDbs D₀).fill R
  have hk : evalWithAnswerFn (keyF π (total π p P T y f D₀) R)
      (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ ⟨Wots.shakeTable P T⟩) Wots.privSeed) =
      fixedKeys (keyF π (total π p P T y f D₀) R) (Wots.shakeTable P T) Wots.privSeed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _
      (@shakeTableCall _ ⟨Wots.shakeTable P T⟩) (Rpm.idHash _) (Rpm.idShake (Wots.shakeTable P T))
      (Rpm.tableEvalHom _ (Wots.shakeTable P T)) Wots.privSeed
  show (fixedKeys _ _ _).1.parameter = _ ∧ (fixedKeys _ _ _).1.root = _
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey _ Wots.privSeed _
    (Completeness.eval_deriveKeys _ _) _ rfl, keyParameter_shakePrefix]
  exact ⟨rfl, hd.root.symm⟩

variable (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
  (hok : FixedTrial.StaticOK π p P T y f k k' h) {R : Bases} {j : @Journal p.params} {l : Log}
  {mo : Cut.Memo}
  (hfit : letI := p.params; Journal.Fits (valid π p P T y (h, k, k')) (reply p P T y) j l mo)
  (hrep : letI := p.params; ∀ r ∈ j.pages, reports π p P T y (total π p P T y f D₀) r)

include hfit in
/-- A successful entry of the log is a page's assembled signature. -/
theorem entry_page {e : Req × Resp} (he : e ∈ l) {σ : @Signature p.params}
    (hs : e.2.map (decSignature p) = some σ) :
    letI := p.params
    ∃ r ∈ j.pages, ∃ (a : Cell) (fnd : @Found p.params), r.batch = some (a, fnd) ∧
      e.1 = r.msg ∧ σ = assemble (data p P T y) (coords p P T y) a fnd := by
  let _ := p.params
  obtain ⟨r, hr, rfl⟩ := hfit.log e he
  cases hb : r.batch with
  | none =>
    exfalso
    change (reply p P T y r).map (decSignature p) = some σ at hs
    unfold reply at hs
    rw [hb] at hs
    cases hs
  | some af =>
    obtain ⟨a, fnd⟩ := af
    refine ⟨r, hr, a, fnd, hb, rfl, ?_⟩
    change (reply p P T y r).map (decSignature p) = some σ at hs
    unfold reply at hs
    rw [hb] at hs
    simp only [Option.map_some, leanSphincs.Quantum.Codec.decSignature_encSignature, Option.some.injEq] at hs
    exact hs.symm

include hf hrep in
/-- The verification digest of a page's signature is its accepted cell's. -/
theorem verify_page {r : @Page p.params} (hr : letI := p.params; r ∈ j.pages) {t : SpongeKeys X Z}
    (hv : valid π p P T y t r) {a : Cell} {fnd : @Found p.params}
    (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    verificationDigest (keyF π (total π p P T y f D₀) R) (pkF π p P T (total π p P T y f D₀) R)
      (decMessage r.msg) (assemble (data p P T y) (coords p P T y) a fnd) =
        truncateMessageDigest (fun _ ↦ a.2) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  obtain ⟨hp, hroot⟩ := pk_spec hf (D₀ := D₀) R
  unfold verificationDigest
  rw [hp, hroot]
  exact digest_page R (hrep r hr) (Page.hit_mem hv.1 hb).1

include hf hfit hrep in
/-- **Kept coverage dominance**: every disclosed leaf of the transcript lands and is a kept leaf of
the journal's disclosed views. -/
theorem kept_dominates :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    Qrom.Assembly.KeptDominates (leanSphincs.Quantum.Fibers.keptLeaves j.seen)
      (disclosed (keyF π (total π p P T y f D₀) R) (pkF π p P T (total π p P T y f D₀) R)
        (trB p l)) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  intro i κ lf hl
  obtain ⟨-, entry, hent, σ, hs, hidx, hleaf⟩ := Finset.mem_filter.1 hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hent
  obtain ⟨r, hr, a, fnd, hb, he1, rfl⟩ := entry_page hfit he hs
  have hd := verify_page hf hrep (R := R) hr (hfit.pages r hr) hb
  dsimp only at hidx hleaf
  rw [he1] at hidx hleaf
  change digestIndex (verificationDigest _ _ _ _) = i at hidx
  rw [hd] at hidx hleaf
  refine ⟨hidx ▸ landed_page (hfit.pages r hr) hb, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    leanSphincs.Quantum.Fibers.outputKept a.2, Journal.mem_seen hr (Page.feed_mem (hfit.pages r hr).1 hb), ?_, ?_⟩⟩
  · rw [← hidx, Qrom.Assembly.Staged.truncate_eq_outputDigest]
    rfl
  · rw [← hleaf, Qrom.Assembly.Staged.truncate_eq_outputDigest]
    rfl

include hf hfit hrep in
/-- **A visited typed pair whose digest lands is a signed pair** of the transcript. -/
theorem visited_signed :
    letI := p.params
    ∀ (m : Message) (ρ : Randomness), visited p j m ρ →
      Landed (blockIndex (keyF π (total π p P T y f D₀) R
        (messageDigestInput (pkF π p P T (total π p P T y f D₀) R).parameter
          (pkF π p P T (total π p P T y f D₀) R).root m ρ))) →
      PairSigned (trB p l) m ρ := by
  let _ := p.params
  rintro m ρ ⟨r, hr, c, hc, rfl, rfl⟩ hl
  obtain ⟨hp, hroot⟩ := pk_spec hf (D₀ := D₀) R
  rw [hp, hroot] at hl
  have hread := read_page R (hrep r hr) hc
  change Landed (blockIndex (hashRead _ (digestAddr _ _ _ c.1))) at hl
  erw [hread] at hl
  obtain ⟨fnd, hb⟩ := Page.hit_of_mem (hfit.pages r hr).1 hc (decide_eq_true hl)
  have hrp : reply p P T y r = some (encSignature (assemble (data p P T y) (coords p P T y) c fnd)) := by
    unfold reply
    rw [hb]
    rfl
  refine ⟨(decMessage r.msg, some (assemble (data p P T y) (coords p P T y) c fnd)),
    List.mem_map.2 ⟨(r.msg, reply p P T y r), hfit.listed r hr, ?_⟩,
    assemble (data p P T y) (coords p P T y) c fnd, rfl, rfl, rfl⟩
  rw [hrp]
  simp only [Option.map_some, leanSphincs.Quantum.Codec.decSignature_encSignature]

include hf hD hok in
/-- **The honest selection memory is the static one** on every active key. -/
theorem sel_eq :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    ∀ K ∈ activeKeys, Qrom.Assembly.honestSel (pkF π p P T (total π p P T y f D₀) R).parameter
      (keyF π (total π p P T y f D₀) R) K
      (keyMessageValue (keyF π (total π p P T y f D₀) R)
        (pkF π p P T (total π p P T y f D₀) R).parameter Wots.privSeed K) =
      staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π k k' h) K := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  intro K hK
  obtain ⟨hp, -⟩ := pk_spec hf (D₀ := D₀) R
  rw [hp]
  obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hK
  have hact : Security.PrunedGraph.KeyActive K.1 K.2.1 K.2.2 :=
    ⟨i, hi, by rw [← hik]; rfl, by rw [← hik]; rfl⟩
  have hd := dataCorrect_material p P T π y hf (DbReg.toDbs D₀).fill R
  have hm : keyMessageValue (keyF π (total π p P T y f D₀) R) (material p P T).P Wots.privSeed K =
      (data p P T y).keyMessage K.1 K.2.1 K.2.2 := (hd.keyMessage _ _ _ hact).symm
  rw [hm]
  exact staticSel_congr hok.2.2.2.2.2.1 (fun i hi l c hc ↦ (agree_withBases hD hok R i hi l c hc).symm) hK

end leanSphincs.QuantumGame.Qrpm.Book
