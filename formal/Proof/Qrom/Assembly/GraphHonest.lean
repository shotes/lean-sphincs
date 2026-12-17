module

public import Proof.Qrom.Assembly.Graph
public import Proof.GraphView.Signer
public import Proof.Quantum.Classification.Fixed
public import Proof.Quantum.Codec.Honest
public import Proof.Qrom.Simulate

@[expose] public section

/-!
# The honest key from the structural table

Key generation with Keccak-256 a fixed function `f` and SHAKE256 read from a table `Tt` returns
the root of the top tree, which is the truncated table value at the top root position `rootAct`
of the structural table `tableT Tt seed` of any digest oracle `H` that answers `f` on the honest
inputs (`root_tab`). The table's secrets are read from `Tt` alone (`otsT`, `ftsT`, `surT`), never
from `f`: the table depends on the SHAKE table, not on the digest oracle. More generally the
public structural data (tree roots and paths, FORS keys and paths: `dataCorrect_tab`) and the
disclosed coordinates (chain values, FORS leaves: `coordinatesCorrect_tab`) are table values, and a
landed signature is assembled from them (`finishSign_tab`).

For the private game of `Qrom.privateWin` (both profiles): `Tg p P T` is the table at the private
material, its root is the root of the private key (`root_eq`) and the public key is `P ‖ root`
(`pk_eq`, `pk_tab`).
-/

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Stopped
open OracleComp OracleSpec

section agrees

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (P : PublicParameter)
  (seed : MasterSeed) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  (H : Address → DigestResponse)

/-- **Consistency from table agreement.** If `f` answers every short input of another length than
`112` as `H` (through `address`), and `H` holds `v` at the cells of `v`, the labels of `v` are
consistent with `f`. -/
theorem consistent_of_agrees
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (hv : (table P (GraphCorrectness.otsSecrets f P seed) (GraphCorrectness.ftsSecrets f P seed)
      sur).Agrees v H) :
    GraphCorrectness.Consistent f P seed (labels sur v) := by
  intro pos hpos
  obtain ⟨k, -, hl⟩ := length_input P (GraphCorrectness.otsSecrets f P seed)
    (GraphCorrectness.ftsSecrets f P seed) sur ⟨pos, hpos⟩ v
  change labels sur v pos = f (input P (GraphCorrectness.otsSecrets f P seed)
    (GraphCorrectness.ftsSecrets f P seed) sur ⟨pos, hpos⟩ v)
  rw [hf _ (length_input_le ..) (by omega), labels, dite_eq_left hpos]
  exact congrArg out (hv ⟨pos, hpos⟩).symm

/-- The boundary of any labels at the seed's surrogates holds the surrogates. -/
theorem boundaryCorrect_labels :
    GraphCorrectness.BoundaryCorrect P seed (labels (GraphCorrectness.surrogates P seed) v) := by
  intro pos val hb
  have hna := boundary_inactive _ pos val hb
  simp only [labels, dite_eq_right hna]
  exact initialLabels_boundary _ pos val hb

end agrees

section typed

variable [Params] (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

/-- The public parameter of the key: the first bytes of the key derivation. -/
def parT : PublicParameter := keyParameter (Tt (keygenHashInput keyTag .keys seed))

/-- The chain starts, read from the SHAKE table. -/
def otsT : Layer → TreeIndex → LeafIndex → ChainIndex → Digest := fun l t a i ↦
  secretOf i.val (Tt (keygenHashInput (parT Tt seed) (.ots l t a) seed))

/-- The FORS leaf secrets, read from the SHAKE table. -/
def ftsT : ForsSecrets := fun idx κ lf ↦
  secretOf lf.val (Tt (keygenHashInput (parT Tt seed) (.fors idx κ) seed))

/-- The surrogates of the top layer, read from the SHAKE table. -/
def surT : Fin maxLayerHeight → Digest :=
  letI : ShakeTable := ⟨Tt⟩
  GraphCorrectness.surrogates (parT Tt seed) seed

/-- The structural table of the key of `seed` under the SHAKE table `Tt`. -/
noncomputable def tableT : RankedTable Act Address DigestResponse :=
  table (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed)

/-- The root of the top layer's tree. -/
def rootPos : Position :=
  GraphCorrectness.treePosition topLayer rootTree (layerHeight topLayer) (layerHeight_le _)
    ⟨0, Nat.two_pow_pos _⟩

theorem active_rootPos : active rootPos := by
  have h := GraphCorrectness.spinePosition_active (layerHeight topLayer)
    (Completeness.keptHeight_le topLayer) (layerHeight_le _)
  have e : (⟨0, Nat.two_pow_pos _⟩ : LeafIndex) =
      ⟨spineIndex (layerHeight topLayer), (GraphCorrectness.spineIndex_range _
        (Completeness.keptHeight_le topLayer) (layerHeight_le _)).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩ :=
    Fin.ext (by simp [spineIndex])
  rw [rootPos, e]
  exact h

/-- The root position, retained. -/
def rootAct : Act := ⟨rootPos, active_rootPos⟩

section agree

variable (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
  (hf : ∀ s v, f (input (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v) =
    out (H (cell (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v)))

/-- The honest labels of the table of `H`. -/
noncomputable def labelsT : CanonicalGraphLabels := labels (surT Tt seed) ((tableT Tt seed).tab H)

theorem otsSecrets_eq : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.otsSecrets f (parT Tt seed) seed = otsT Tt seed := by
  let _ : ShakeTable := ⟨Tt⟩
  funext l t a i
  exact Completeness.otsSecret_eq f (parT Tt seed) l t a seed i

theorem ftsSecrets_eq : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.ftsSecrets f (parT Tt seed) seed = ftsT Tt seed := by
  let _ : ShakeTable := ⟨Tt⟩
  funext idx κ lf
  exact Completeness.forsSecretValue_eq f (parT Tt seed) idx κ seed lf

include hf in
/-- **Consistency**: the labels of the table of `H` are the answers of `f` at their inputs. -/
theorem consistent_tab : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.Consistent f (parT Tt seed) seed (labelsT Tt seed H) := by
  let _ : ShakeTable := ⟨Tt⟩
  intro pos hpos
  rw [otsSecrets_eq, ftsSecrets_eq]
  change labels (surT Tt seed) ((tableT Tt seed).tab H) pos =
    f (input (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) ⟨pos, hpos⟩
      ((tableT Tt seed).tab H))
  rw [hf, labels, dite_eq_left hpos]
  exact congrArg out ((tableT Tt seed).tab_eq H ⟨pos, hpos⟩)

/-- The boundary holds the surrogates. -/
theorem boundary_tab : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.BoundaryCorrect (parT Tt seed) seed (labelsT Tt seed H) := by
  let _ : ShakeTable := ⟨Tt⟩
  intro pos val hb
  have hna := boundary_inactive _ pos val hb
  simp only [labelsT, labels, dite_eq_right hna]
  exact initialLabels_boundary _ pos val hb

include hf in
/-- **The public structural data are table values**: the root, the trees' roots and paths, the
FORS keys and paths of the honest key. -/
theorem dataCorrect_tab : letI : ShakeTable := ⟨Tt⟩
    GraphView.DataCorrect f (parT Tt seed) seed (GraphView.publicData (labelsT Tt seed H)) := by
  let _ : ShakeTable := ⟨Tt⟩
  exact GraphView.publicData_correct f (parT Tt seed) seed _ (consistent_tab Tt seed f H hf)
    (boundary_tab Tt seed H)

include hf in
/-- **The disclosed coordinates are table values or secrets**: every chain value and FORS leaf. -/
theorem coordinatesCorrect_tab : letI : ShakeTable := ⟨Tt⟩
    GraphView.CoordinatesCorrect f (parT Tt seed) seed
      (HiddenGraph.coordinates (otsT Tt seed) (ftsT Tt seed) (labelsT Tt seed H)) := by
  let _ : ShakeTable := ⟨Tt⟩
  have h := GraphView.coordinates_correct f (parT Tt seed) seed _ (consistent_tab Tt seed f H hf)
  rwa [otsSecrets_eq, ftsSecrets_eq] at h

include hf in
/-- **The signature from the table.** A landed signature of the honest key is assembled from the
table's public data and coordinates, `f` being read only at the digest and encoding inputs. -/
theorem finishSign_tab (message : Message) (randomness : Randomness) {prf : HashOutput}
    (hland : Landed (digestIndex (evalWithAnswerFn f (messageDigest (parT Tt seed)
      (GraphView.publicData (labelsT Tt seed H)).root message randomness :
        OracleComp HashSpec MessageDigest)))) :
    letI : ShakeTable := ⟨Tt⟩
    evalWithAnswerFn f (Seeded.finishSign (Completeness.honestKey f seed (parT Tt seed)
      (GraphView.publicData (labelsT Tt seed H)).root prf) message randomness) =
      GraphView.assembled f (parT Tt seed) (GraphView.publicData (labelsT Tt seed H))
        (HiddenGraph.coordinates (otsT Tt seed) (ftsT Tt seed) (labelsT Tt seed H)) message
        randomness := by
  let _ : ShakeTable := ⟨Tt⟩
  exact GraphView.eval_finishSign_assembled f (parT Tt seed) seed _ _ (dataCorrect_tab Tt seed f H hf)
    (coordinatesCorrect_tab Tt seed f H hf) message randomness hland

include hf in
/-- **The root is a table value.** If `f` answers the honest inputs as the digest oracle `H`, the
root of the key is the truncated value of the table of `H` at the root position. -/
theorem root_tab : (QuantumClassification.fixedKeys f Tt seed).2.root =
      truncateHash (out ((tableT Tt seed).tab H rootAct)) := by
  let _ : ShakeTable := ⟨Tt⟩
  have hroot := (dataCorrect_tab Tt seed f H hf).root
  have hr : labels (surT Tt seed) ((tableT Tt seed).tab H) rootPos =
      out ((tableT Tt seed).tab H rootAct) := labels_active _ _ rootAct
  change truncateHash (labelsT Tt seed H rootPos) = _ at hroot
  rw [labelsT, hr] at hroot
  have hk : evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tt⟩) seed) = QuantumClassification.fixedKeys f Tt seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
      (Rpm.idHash f) (Rpm.idShake Tt) (Rpm.tableEvalHom f Tt) seed
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey f seed _ (eval_deriveKeys f seed) _ rfl,
    keyParameter_shakePrefix]
  exact hroot.symm

end agree

end typed

/-! ## The private game -/

section profile

open Spec Private

/-- A byte-level hash of 32-byte outputs as the proofs' Keccak-256 table. -/
def keccakOf [Params] (G : Hash) : QueryImpl HashSpec Id := fun x ↦ ofBytesLE 32 (G x)

/-- The private expansion material as the proofs' SHAKE256 table. -/
def shakeOf [Params] (P : Word) (T : Table) : HashInput → ShakeOutput :=
  fun x ↦ ofBytesLE shakeBytes (expansion P zeros T x shakeBytes)

theorem resize_take (x : Bytes) {l n : ℕ} (h : l ≤ n) : (resize x n).take l = resize x l := by
  simp only [resize, List.take_append, List.take_take, List.length_take, List.take_replicate,
    Nat.min_eq_left h]
  congr 2
  omega

/-- The private hashes are the two fixed functions `keccakOf`, `shakeOf`. -/
theorem hashesAgree [Params] {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word) (T : Table) :
    HashesAgree (hashes G P zeros T) (keccakOf G) (shakeOf P T) := by
  refine ⟨fun x ↦ (bytesLE_ofBytesLE (len x)).symm, fun x l hl ↦ ?_⟩
  show expansion P zeros T x l =
    (bytesLE shakeBytes (ofBytesLE shakeBytes (expansion P zeros T x shakeBytes))).take l
  have hlen : (expansion P zeros T x shakeBytes).length = shakeBytes := length_resize ..
  rw [bytesLE_ofBytesLE hlen, expansion, expansion, resize_take _ hl]

variable (p : Profile) (P : Word) (T : Table)

/-- **The structural table of the private game** of the profile `p` at the private material
`P, T`: the secrets are the slots of `T`, the seed the zero seed of `Private.detached`. -/
noncomputable def Tg : @RankedTable (@Act p.params) Address DigestResponse :=
  @tableT p.params (@shakeOf p.params P T) (decSeed zeros)

/-- The root bytes of a table assignment: the low 20 bytes at the top root position. -/
noncomputable def rootV (v : @Act p.params → DigestResponse) : Bytes :=
  (bytesLE 32 (out (v (@rootAct p.params)))).take 20

/-- **The root of the private key is the table's root value.** -/
theorem root_eq (H : Qrom.Digests) : Stopped.root p (Qrom.publicH H) P T = rootV p ((Tg p P T).tab H) := by
  let _ : Params := p.params
  have len := length_withBases (Qrom.publicH_length H) Stopped.zeroBases
  have hk := leanSphincs.Quantum.Codec.keygen_seed (hashesAgree len P T) zeros
  have hr := root_tab (shakeOf P T) (decSeed zeros) (keccakOf (withBases (Qrom.publicH H)
    Stopped.zeroBases)) H fun s v ↦ by
      obtain ⟨k, -, hl⟩ := length_input (parT (shakeOf P T) (decSeed zeros))
        (otsT (shakeOf P T) (decSeed zeros)) (ftsT (shakeOf P T) (decSeed zeros))
        (surT (shakeOf P T) (decSeed zeros)) s v
      show ofBytesLE 32 (withBases (Qrom.publicH H) Stopped.zeroBases _) = _
      rw [withBases, dite_eq_right (by omega)]
      exact ofBytesLE_bytesLE _
  have hroot : Stopped.root p (Qrom.publicH H) P T = bytesLE hashBytes
      (QuantumClassification.fixedKeys (keccakOf (withBases (Qrom.publicH H) Stopped.zeroBases))
        (shakeOf P T) (decSeed zeros)).2.root := by
    show (Gen.keygen (hashes (withBases (Qrom.publicH H) Stopped.zeroBases) P zeros T) zeros.toList
      p.b).run.2.root = _
    rw [hk]
    rfl
  rw [rootV, take_bytesLE, hroot]
  exact congrArg (bytesLE hashBytes) hr

/-- **The public key of the private game** is `P ‖ root`, for every bases. -/
theorem pk_eq {G : Hash} (len : ∀ x, (G x).length = 32) (R : Bases) :
    (detached p G P T R).pk = P.toList ++ Stopped.root p G P T := by
  let _ : Params := p.params
  have hH := hashesAgree (length_withBases len R) P T
  obtain ⟨hkey, -, hP, -⟩ := Stopped.key_spec p len P T R
  rw [leanSphincs.Quantum.Codec.keygen_seed hH zeros] at hkey
  show (Gen.keygen (hashes (withBases G R) P zeros T) zeros.toList p.b).run.1 = _
  rw [leanSphincs.Quantum.Codec.keygen_seed hH zeros, Stopped.root, ← hP, ← hkey]
  rfl

/-- The public key of the private game from the table. -/
theorem pk_tab (H : Qrom.Digests) (R : Bases) :
    (detached p (Qrom.publicH H) P T R).pk = P.toList ++ rootV p ((Tg p P T).tab H) := by
  rw [pk_eq p P T (Qrom.publicH_length H), root_eq]

end profile

end leanSphincs.QuantumGame.Qrom.Graph
