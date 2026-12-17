module

public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Quantum.Stopped.ConcreteSign

@[expose] public section

/-!
# The honest signer reads the structural table and unaddressed inputs only

Off the structural cells (`AgreeOff`: inputs of at most 842 bytes that address no position) the
honest signer reads Keccak-256 only at the randomizer, digest and encoding inputs; everything else it
reads is a table value or a secret (`GraphHonest.finishSign_tab`). So two answer functions that
agree off the cells and have the same structural table sign alike (`sign_congr`).
-/

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Stopped
open OracleComp OracleSpec

section typed

variable [Params]

/-- Two answer functions agree on every input of at most 842 bytes addressing no position. -/
def AgreeOff (f f' : QueryImpl HashSpec Id) : Prop :=
  ∀ x : HashInput, x.length ≤ 842 → posOf (address x) = none → f x = f' x

theorem agreeOff_messageDigest {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (root : Digest) (m : Message) (r : Randomness) :
    f (messageDigestInput P' root m r) = f' (messageDigestInput P' root m r) := by
  have hl := messageDigestInput_length' P' root m r
  rw [hashBytes_eq] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

theorem agreeOff_randomizer {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (prf : HashOutput) (P' : PublicParameter) (m : Message) :
    f (randomizerHashInput prf P' m) = f' (randomizerHashInput prf P' m) := by
  have hl := randomizerHashInput_length prf P' m
  rw [hashBytes_eq] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

theorem agreeOff_encoding {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (l : Layer) (t : TreeIndex) (a : LeafIndex) {x : HashInput}
    (hx : x.length = 24) :
    f (tweakableHashInput P' (.encoding l t a) x) = f' (tweakableHashInput P' (.encoding l t a) x) := by
  have hl := tweakableHashInput_length' P' (.encoding l t a) x
  rw [hashBytes_eq, hx] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

/-- The randomizer scan reads only the digest inputs. -/
theorem eval_signDigestLoop_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    {sk sk' : Seeded.SecretKey} (hp : sk.parameter = sk'.parameter) (hr : sk.root = sk'.root)
    (m : Message) (L : ℕ) (r : Randomness) :
    evalWithAnswerFn f (Seeded.signDigestLoop sk m L r : OracleComp HashSpec _) =
      evalWithAnswerFn f' (Seeded.signDigestLoop sk' m L r : OracleComp HashSpec _) := by
  rw [Stopped.eval_signDigestLoop_find, Stopped.eval_signDigestLoop_find, hp, hr]
  simp only [hashRead, agreeOff_messageDigest h]

theorem firstEncoding_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (l : Layer) (t : TreeIndex) (a : LeafIndex) {msg : HashInput}
    (hm : msg.length = 20) :
    ∀ n c, Prefix.firstEncoding f P' l t a msg n c = Prefix.firstEncoding f' P' l t a msg n c
  | 0, _ => rfl
  | n + 1, c => by
    have e : evalWithAnswerFn f (encode P' l t a msg (BitVec.ofNat counterBits c) :
        OracleComp HashSpec (Option Encoding)) = evalWithAnswerFn f' (encode P' l t a msg
          (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) := by
      simp only [encode, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure]
      rw [agreeOff_encoding h P' l t a (by
        simp only [List.length_append, hm, bytesBE, List.length_reverse, bytesLE,
          List.length_ofFn])]
    simp only [Prefix.firstEncoding, e, firstEncoding_congr h P' l t a hm n (c + 1)]

theorem keyMessage_length (data : GraphView.PublicData) (l : Layer) (t : TreeIndex) (a : LeafIndex) :
    (data.keyMessage l t a).length = 20 := by
  unfold GraphView.PublicData.keyMessage
  split <;> simp [rootPayload, bytesLE, hashBytes_eq]

/-- The assembled signature reads only the digest and encoding inputs. -/
theorem assembled_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f') (P' : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) (r : Randomness) :
    GraphView.assembled f P' data table m r = GraphView.assembled f' P' data table m r := by
  have hd : evalWithAnswerFn f (messageDigest P' data.root m r : OracleComp HashSpec MessageDigest) =
      evalWithAnswerFn f' (messageDigest P' data.root m r : OracleComp HashSpec MessageDigest) := by
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
      eval_oracleHash, evalWithAnswerFn_pure, agreeOff_messageDigest h]
  have hk : ∀ (l : Layer) (t : TreeIndex) (a : LeafIndex) n c,
      Prefix.firstEncoding f P' l t a (data.keyMessage l t a) n c =
        Prefix.firstEncoding f' P' l t a (data.keyMessage l t a) n c :=
    fun l t a ↦ firstEncoding_congr h P' l t a (keyMessage_length data l t a)
  have he : ∀ index, GraphView.assembledEncodings f P' data index =
      GraphView.assembledEncodings f' P' data index := fun index ↦ by
    simp only [GraphView.assembledEncodings, hk]
  simp only [GraphView.assembled, hd, he]

theorem eval_sign_eq [ShakeTable] (g : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message) :
    evalWithAnswerFn g (Seeded.sign sk m : OracleComp HashSpec (Option Signature)) =
      match evalWithAnswerFn g (Seeded.signDigestLoop sk m digestAttemptLimit
          (evalWithAnswerFn g (deriveRandomizer sk.prf sk.parameter m : OracleComp HashSpec _)) :
            OracleComp HashSpec _) with
      | none => none
      | some (r, _) => evalWithAnswerFn g (Seeded.finishSign sk m r) := by
  unfold Seeded.sign
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  cases evalWithAnswerFn g (Seeded.signDigestLoop sk m digestAttemptLimit
      (evalWithAnswerFn g (deriveRandomizer sk.prf sk.parameter m : OracleComp HashSpec _)) :
        OracleComp HashSpec _) with
  | none => rfl
  | some found => rfl

section keys

variable (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

/-- The SHAKE-derived `SK.prf` of the key. -/
def prfT : HashOutput := keyPrf (shakePrefix .keys (Tt (keygenHashInput keyTag .keys seed)))

/-- Key generation with fixed functions returns the honest key at the root it computes. -/
theorem fixedKeys_snd (g : QueryImpl HashSpec Id) :
    (QuantumClassification.fixedKeys g Tt seed).2 =
      letI : ShakeTable := ⟨Tt⟩
      honestKey g seed (parT Tt seed) (evalWithAnswerFn g (Seeded.treeRoot (parT Tt seed) topLayer
        rootTree seed : OracleComp HashSpec Digest)) (prfT Tt seed) := by
  let _ : ShakeTable := ⟨Tt⟩
  have hk : evalWithAnswerFn g (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tt⟩) seed) = QuantumClassification.fixedKeys g Tt seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
      (Rpm.idHash g) (Rpm.idShake Tt) (Rpm.tableEvalHom g Tt) seed
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey g seed _ (eval_deriveKeys g seed) _ rfl,
    keyParameter_shakePrefix]
  rfl

/-- The signer with fixed functions is the signer in the one-oracle world. -/
theorem fixedSign_eq (g : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message) :
    QuantumClassification.fixedSign g Tt sk m =
      letI : ShakeTable := ⟨Tt⟩
      evalWithAnswerFn g (Seeded.sign sk m : OracleComp HashSpec (Option Signature)) :=
  (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
    (Rpm.idHash g) (Rpm.idShake Tt) (Rpm.tableEvalHom g Tt) sk m).symm

/-- **The honest signer reads the table and the unaddressed inputs only.** Two answer functions
that answer the honest inputs by digest oracles with the same structural table, and agree off the
structural cells, sign alike under their keys. -/
theorem sign_congr (f f' : QueryImpl HashSpec Id) (H H' : Address → DigestResponse)
    (hf : ∀ s v, f (input (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v) =
      out (H (cell (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v)))
    (hf' : ∀ s v, f' (input (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v) =
      out (H' (cell (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v)))
    (htab : (tableT Tt seed).tab H = (tableT Tt seed).tab H') (hoff : AgreeOff f f') (m : Message) :
    QuantumClassification.fixedSign f Tt (QuantumClassification.fixedKeys f Tt seed).2 m =
      QuantumClassification.fixedSign f' Tt (QuantumClassification.fixedKeys f' Tt seed).2 m := by
  let _ : ShakeTable := ⟨Tt⟩
  have hl : labelsT Tt seed H = labelsT Tt seed H' := by rw [labelsT, labelsT, htab]
  have hd := dataCorrect_tab Tt seed f H hf
  have hd' := dataCorrect_tab Tt seed f' H' hf'
  rw [hl] at hd
  rw [fixedSign_eq, fixedSign_eq, fixedKeys_snd, fixedKeys_snd, ← hd.root, ← hd'.root,
    eval_sign_eq, eval_sign_eq]
  simp only [deriveRandomizer, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure,
    agreeOff_randomizer hoff]
  rw [eval_signDigestLoop_congr hoff (sk := honestKey f seed (parT Tt seed)
    (GraphView.publicData (labelsT Tt seed H')).root (prfT Tt seed)) (sk' := honestKey f' seed
      (parT Tt seed) (GraphView.publicData (labelsT Tt seed H')).root (prfT Tt seed)) rfl rfl]
  cases hloop : evalWithAnswerFn f' (Seeded.signDigestLoop (honestKey f' seed (parT Tt seed)
      (GraphView.publicData (labelsT Tt seed H')).root (prfT Tt seed)) m digestAttemptLimit
      (truncateHashBE (f' (randomizerHashInput (prfT Tt seed) (parT Tt seed) m))) :
        OracleComp HashSpec _) with
  | none => rfl
  | some found =>
    obtain ⟨r, i⟩ := found
    have hland := Completeness.signDigestLoop_spec f' _ m _ _ hloop
    have hland' : Landed (digestIndex (evalWithAnswerFn f' (messageDigest (parT Tt seed)
        (GraphView.publicData (labelsT Tt seed H')).root m r : OracleComp HashSpec MessageDigest))) :=
      hland
    have hdig : evalWithAnswerFn f (messageDigest (parT Tt seed)
        (GraphView.publicData (labelsT Tt seed H')).root m r : OracleComp HashSpec MessageDigest) =
        evalWithAnswerFn f' (messageDigest (parT Tt seed)
          (GraphView.publicData (labelsT Tt seed H')).root m r : OracleComp HashSpec MessageDigest) := by
      simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
        eval_oracleHash, evalWithAnswerFn_pure, agreeOff_messageDigest hoff]
    have e := finishSign_tab Tt seed f H hf m r (prf := prfT Tt seed) (by rw [hl, hdig]; exact hland')
    have e' := finishSign_tab Tt seed f' H' hf' m r (prf := prfT Tt seed) hland'
    rw [hl] at e
    change evalWithAnswerFn f (Seeded.finishSign _ m r) = evalWithAnswerFn f' (Seeded.finishSign _ m r)
    rw [e, e', assembled_congr hoff]

end keys

end typed

/-! ## The private game -/

section profile

open Spec Private

theorem keccakOf_publicH [Params] (H : Qrom.Digests) (R : Bases) {x : Bytes} (hx : x.length ≠ 112) :
    keccakOf (withBases (Qrom.publicH H) R) x = out (H (address x)) := by
  show ofBytesLE 32 (withBases (Qrom.publicH H) R x) = _
  rw [withBases, dite_eq_right hx]
  exact ofBytesLE_bytesLE _

theorem keccakOf_input [Params] (H : Qrom.Digests) (R : Bases) (P' : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (sur : Fin maxLayerHeight → Digest) (s : Act) (v : Act → DigestResponse) :
    keccakOf (withBases (Qrom.publicH H) R) (input P' ots fts sur s v) =
      out (H (cell P' ots fts sur s v)) := by
  obtain ⟨k, -, hl⟩ := length_input P' ots fts sur s v
  exact keccakOf_publicH H R (by omega)

theorem agreeOff_publicH [Params] {H H' : Qrom.Digests} (h : ∀ z, posOf z = none → H z = H' z)
    (R : Bases) : AgreeOff (keccakOf (withBases (Qrom.publicH H) R))
      (keccakOf (withBases (Qrom.publicH H') R)) := fun x _ hz ↦ by
  by_cases hx : x.length = 112
  · show ofBytesLE 32 (withBases (Qrom.publicH H) R x) = ofBytesLE 32 (withBases (Qrom.publicH H') R x)
    rw [withBases, withBases, dite_eq_left hx, dite_eq_left hx]
  · rw [keccakOf_publicH H R hx, keccakOf_publicH H' R hx, h _ hz]

variable (p : Profile) (P : Word) (T : Table)

/-- **Locality of the private signer.** Two digest oracles with the same structural table that
agree on every unaddressed input give the same signing answers. -/
theorem sign_congr_bytes (H H' : Qrom.Digests) (htab : (Tg p P T).tab H = (Tg p P T).tab H')
    (hoff : ∀ z, @posOf p.params z = none → H z = H' z) (R : Bases) (m : Req) :
    (detached p (Qrom.publicH H) P T R).sign m = (detached p (Qrom.publicH H') P T R).sign m := by
  let _ : Params := p.params
  have hH := hashesAgree (length_withBases (Qrom.publicH_length H) R) P T
  have hH' := hashesAgree (length_withBases (Qrom.publicH_length H') R) P T
  change (honest p zeros (hashes (withBases (Qrom.publicH H) R) P zeros T)).sign m =
    (honest p zeros (hashes (withBases (Qrom.publicH H') R) P zeros T)).sign m
  rw [leanSphincs.Quantum.Codec.honest_sign hH zeros m,
    leanSphincs.Quantum.Codec.honest_sign hH' zeros m]
  exact congrArg (Option.map encSignature) (sign_congr (shakeOf P T) (decSeed zeros) _ _ H H'
    (keccakOf_input H R _ _ _ _) (keccakOf_input H' R _ _ _ _) htab (agreeOff_publicH hoff R)
    (decMessage m))

/-- The private signer at a table assignment `v` and a digest oracle `g` read off the cells: the
signer at runtime 1, `g` with the cells of `v` hardwired to `v`. -/
noncomputable def signV (R : Bases) (v : @Act p.params → DigestResponse) (g : Qrom.Digests)
    (m : Req) : Resp :=
  (detached p (Qrom.publicH ((Tg p P T).toLazy.fill v v g)) P T R).sign m

theorem fill_tab_self (H : Qrom.Digests) :
    (Tg p P T).toLazy.fill ((Tg p P T).tab H) ((Tg p P T).tab H) H = H :=
  (Tg p P T).fill_eq_self ((Tg p P T).agrees_tab H)

/-- The signer is its table form at the table of the oracle. -/
theorem sign_eq_signV (H : Qrom.Digests) (R : Bases) (m : Req) :
    (detached p (Qrom.publicH H) P T R).sign m = signV p P T R ((Tg p P T).tab H) H m := by
  rw [signV, fill_tab_self]

/-- **The table form reads the oracle only off the cells.** -/
theorem signV_congr (R : Bases) (v : @Act p.params → DigestResponse) {g g' : Qrom.Digests}
    (h : ∀ z, @posOf p.params z = none → g z = g' z) (m : Req) :
    signV p P T R v g m = signV p P T R v g' m := by
  let _ : Params := p.params
  refine sign_congr_bytes p P T _ _ (by rw [(Tg p P T).tab_fill, (Tg p P T).tab_fill]) (fun z hz ↦ ?_)
    R m
  have hc := (Tg p P T).cell_ne_of_addr_eq_none (show (Tg p P T).addr z = none from hz)
  rw [(Tg p P T).fill_of_forall_ne (hc · v), (Tg p P T).fill_of_forall_ne (hc · v), h z hz]

end profile

end leanSphincs.QuantumGame.Qrom.Graph
