module

public import Proof.Qrpm.Assembly.CoreTable
public import Proof.Quantum.StaticWave.WotsBound

@[expose] public section

/-!
# The hardwired permutation computes the coordinates' graph labels

Runtime 1 of `Core.graphWin` runs the read game against the functions
`overwrite (frozen M π y f) t` (`Core.avg_eq_runtime1_hw`): the sampled functions `t` with the
visited `k`, `k'` rows of the joint key `f` and the `h` cells of all structural rounds hardwired.
The permutation the honest algorithms see is `σ = toKeccak (spongePerm (overwrite (frozen M π y f) t) π)`.

On the physical mask `Function.Injective (capAt M π y f)` (the guard of `graphWin`), for **every**
`t`:

* `tab_overwrite`: the structural rounds at the actual functions (the programmed keys, not `f`'s)
  have output rates exactly `y`;
* `keccakOf_lab`: the Keccak-256 of `σ` at the canonical input of every non-external position is
  its label `lab M y`;
* for the private material `material p P T` (both profiles): the labels `lab M y` are
  `Consistent` with the private game's Keccak-256 (`consistent_material`) and `BoundaryCorrect`
  at the key's surrogates, which are the standard profile's external overrides
  (`boundary_material`); all public structural data of the key are `publicData (lab M y)`
  (`dataCorrect_material`);
* `root_material`, `honestAt_pk`: the root and the public key (`P ‖ root ‖ surrogate nodes`) are
  functions of `y` alone, independent of `π`, `f` and `t`; `keyProg_pk` is the key the read
  game's key generation returns, `honestAt_pk_automated` the automated profile's.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphLabels

open Paths Core Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Completeness _root_.Quantum _root_.Quantum.Sponge
open OracleComp OracleSpec

section hardwired

variable [Params] (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X)

/-- The programmed joint key agrees with `f` on the exposed rows. -/
theorem program_rows (f u : JointKey) :
    ∀ q ∈ rows M π y f, program (rows M π y f) u q.1 = q.2 := fun q hq ↦
  (program_of_mem (g := f) (fun r hr ↦ (expose_graph _ f r hr).symm)
    (List.mem_map_of_mem hq) u).trans (expose_graph _ f q hq)

/-- **The hardwired functions realize the coordinates.** On the mask, at the functions
`overwrite (frozen M π y f) t`, for every `t`, the structural rounds output exactly `y`. -/
theorem tab_overwrite {f : JointKey} (hf : Function.Injective (capAt M π y f))
    (t : SpongeKeys X Z) :
    (table M π (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2).tab
      (overwrite (frozen M π y f) t).1 = y := by
  obtain ⟨h, kk⟩ := t
  obtain ⟨u, rfl⟩ := keys.surjective kk
  rw [overwrite_frozen]
  obtain ⟨hm, hc, -⟩ := stopped_keys M π y f _ (program_rows M π y f u)
  refine MaskTable.tab_unique fun r ↦ ?_
  have e1 : (table M π (keys (program (rows M π y f) u)).1
      (keys (program (rows M π y f) u)).2).cell r y =
      (table M π (keys f).1 (keys f).2).cell r y := congrFun hc r
  have e2 : (table M π (keys (program (rows M π y f) u)).1
      (keys (program (rows M π y f) u)).2).off r y =
      (table M π (keys f).1 (keys f).2).off r y := congrArg Prod.fst (congrFun hm r)
  have hi : (table M π (keys f).1 (keys f).2).Inj y := hf
  rw [e1, e2]
  dsimp only
  rw [MaskTable.fillV, MaskTable.fill_cell hi, add_sub_cancel]

/-- **The actual transformed permutation computes the labels.** On the mask, for every `t`, the
Keccak-256 of the permutation seen by runtime 1 maps the canonical input of every non-external
position at the labels `lab M y` to its label. -/
theorem keccakOf_lab {f : JointKey} (hf : Function.Injective (capAt M π y f))
    (t : SpongeKeys X Z) (s : Position) (hs : M.ovr s = none) :
    Spec.keccakOf (toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (canonicalGraphInput M.P M.ots M.fts s (lab M y)) = lab M y s := by
  have e := agrees_lab M π (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
    (overwrite (frozen M π y f) t).1 s hs
  rw [tab_overwrite M π y hf t] at e
  exact (keccakOf_sigmaOf _ _).trans e

end hardwired

/-! ## The typed graph of the key -/

section typed

variable [Params] (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

theorem length_canonical_ne (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (L : CanonicalGraphLabels) (s : Position) :
    (canonicalGraphInput P ots fts s L).length ≠ 112 := by
  rw [Qrom.Graph.length_canonical]
  omega

/-- **Consistency** of any labels the permutation computes off the external positions. -/
theorem consistent_of_lab (M : Mat) (y : Round → X) (F : QueryImpl HashSpec Id)
    (hP : M.P = Qrom.Graph.parT Tt seed) (hots : M.ots = Qrom.Graph.otsT Tt seed)
    (hfts : M.fts = Qrom.Graph.ftsT Tt seed)
    (hF : ∀ s, active s → F (canonicalGraphInput M.P M.ots M.fts s (lab M y)) = lab M y s) :
    letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.Consistent F (Qrom.Graph.parT Tt seed) seed (lab M y) := by
  let _ : ShakeTable := ⟨Tt⟩
  intro s hs
  rw [Qrom.Graph.otsSecrets_eq, Qrom.Graph.ftsSecrets_eq, ← hP, ← hots, ← hfts, hF s hs]

/-- **The surrogate override is the boundary.** -/
theorem boundary_of_lab (M : Mat) (y : Round → X)
    (hinit : ∀ s, ¬active s → M.ovr s = some (initialLabels (Qrom.Graph.surT Tt seed) s)) :
    letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.BoundaryCorrect (Qrom.Graph.parT Tt seed) seed (lab M y) := by
  let _ : ShakeTable := ⟨Tt⟩
  intro pos val hb
  have e : lab M y pos = initialLabels (Qrom.Graph.surT Tt seed) pos := by
    unfold lab
    rw [hinit pos (boundary_inactive _ pos val hb)]
    rfl
  rw [e]
  exact initialLabels_boundary _ pos val hb

/-- **The key's root from consistent labels.** -/
theorem fixedKeys_root (F : QueryImpl HashSpec Id) (L : CanonicalGraphLabels)
    (hc : letI : ShakeTable := ⟨Tt⟩
      GraphCorrectness.Consistent F (Qrom.Graph.parT Tt seed) seed L)
    (hb : letI : ShakeTable := ⟨Tt⟩
      GraphCorrectness.BoundaryCorrect (Qrom.Graph.parT Tt seed) seed L) :
    (QuantumClassification.fixedKeys F Tt seed).2.root = truncateHash (L Qrom.Graph.rootPos) := by
  let _ : ShakeTable := ⟨Tt⟩
  have hroot := (GraphView.publicData_correct F (Qrom.Graph.parT Tt seed) seed L hc hb).root
  change truncateHash (L Qrom.Graph.rootPos) = _ at hroot
  have hk : evalWithAnswerFn F (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tt⟩) seed) = QuantumClassification.fixedKeys F Tt seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
      (Rpm.idHash F) (Rpm.idShake Tt) (Rpm.tableEvalHom F Tt) seed
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey F seed _ (eval_deriveKeys F seed) _ rfl,
    keyParameter_shakePrefix]
  exact hroot.symm

end typed

/-! ## The private material, both profiles -/

section keccak

variable [Params]

/-- The private game's Keccak-256 at the actual permutation, on the graph's inputs. -/
theorem keccakTable_withBases_eq (σ : Permutation) (R : Bases) (x : HashInput)
    (hx : x.length ≠ 112) :
    Wots.keccakTable (withBases (publicH σ) R) x = Spec.keccakOf σ x := by
  rw [Wots.keccakTable_withBases _ _ hx, Wots.keccakTable_qrpm]

end keccak

section material

variable (p : Profile) (P : Word) (T : Table) (π : Equiv.Perm (X × Z))

theorem material_active (s : @Position p.params) (hs : @active p.params s) :
    letI := p.params
    (material p P T).ovr s = none := by
  let _ : Params := p.params
  show (if active s then none else _) = none
  exact ite_eq_left hs

theorem material_inactive (s : @Position p.params) (hs : ¬@active p.params s) :
    letI := p.params
    (material p P T).ovr s =
      some (initialLabels (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) s) := by
  let _ : Params := p.params
  show (if active s then none else _) = _
  exact ite_eq_right hs

variable (y : @Round p.params → X) {f : JointKey}

/-- **Consistency at the actual permutation**: on the mask, for every `t`, the labels
`lab (material p P T) y` are the private game's Keccak-256 answers at their graph inputs. -/
theorem consistent_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    GraphCorrectness.Consistent
      (Wots.keccakTable (withBases (publicH (toKeccak (spongePerm
        (overwrite (frozen (material p P T) π y f) t) π))) R))
      (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed) Wots.privSeed
      (lab (material p P T) y) := by
  let _ : Params := p.params
  refine consistent_of_lab _ _ (material p P T) y _ rfl rfl rfl fun s hs ↦ ?_
  rw [keccakTable_withBases_eq _ R _ (length_canonical_ne _ _ _ _ _)]
  exact keccakOf_lab (material p P T) π y hf t s (material_active p P T s hs)

/-- **The boundary holds the key's surrogates** (the standard profile's ten public nodes). -/
theorem boundary_material :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    GraphCorrectness.BoundaryCorrect (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed)
      Wots.privSeed (lab (material p P T) y) := by
  let _ : Params := p.params
  exact boundary_of_lab _ _ (material p P T) y (material_inactive p P T)

/-- **All public structural data of the key are the coordinates' labels.** -/
theorem dataCorrect_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    GraphView.DataCorrect
      (Wots.keccakTable (withBases (publicH (toKeccak (spongePerm
        (overwrite (frozen (material p P T) π y f) t) π))) R))
      (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed) Wots.privSeed
      (GraphView.publicData (lab (material p P T) y)) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  exact GraphView.publicData_correct _ _ _ _ (consistent_material p P T π y hf t R)
    (boundary_material p P T y)

/-- **The disclosed coordinates** (chain values, FORS leaves) are the labels or the secrets. -/
theorem coordinatesCorrect_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    GraphView.CoordinatesCorrect
      (Wots.keccakTable (withBases (publicH (toKeccak (spongePerm
        (overwrite (frozen (material p P T) π y f) t) π))) R))
      (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed) Wots.privSeed
      (HiddenGraph.coordinates (Qrom.Graph.otsT (Wots.shakeTable P T) Wots.privSeed)
        (Qrom.Graph.ftsT (Wots.shakeTable P T) Wots.privSeed) (lab (material p P T) y)) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  have h := GraphView.coordinates_correct _ _ _ _ (consistent_material p P T π y hf t R)
  rwa [Qrom.Graph.otsSecrets_eq, Qrom.Graph.ftsSecrets_eq] at h

/-- **The signer at the actual permutation** assembles a landed signature from the coordinates'
public data and coordinates; the permutation is read only at the digest and encoding inputs. -/
theorem finishSign_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) (message : Message) (randomness : @Randomness p.params)
    {prf : HashOutput} :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P T⟩
    let F := Wots.keccakTable (withBases (publicH (toKeccak (spongePerm
      (overwrite (frozen (material p P T) π y f) t) π))) R)
    let Pk := Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed
    let D := GraphView.publicData (lab (material p P T) y)
    Landed (digestIndex (evalWithAnswerFn F
      (messageDigest Pk D.root message randomness : OracleComp HashSpec MessageDigest))) →
    evalWithAnswerFn F (Seeded.finishSign (Completeness.honestKey F Wots.privSeed Pk D.root prf)
      message randomness) =
      GraphView.assembled F Pk D
        (HiddenGraph.coordinates (Qrom.Graph.otsT (Wots.shakeTable P T) Wots.privSeed)
          (Qrom.Graph.ftsT (Wots.shakeTable P T) Wots.privSeed) (lab (material p P T) y))
        message randomness := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  intro F Pk D hland
  exact GraphView.eval_finishSign_assembled F Pk Wots.privSeed _ _
    (dataCorrect_material p P T π y hf t R) (coordinatesCorrect_material p P T π y hf t R)
    message randomness hland

/-- **The active graph labels.** `lab (material p P T) y` is the QROM graph's labelling
(`Qrom.Graph.labels`) at the key's surrogates of the active values read off `y`. -/
theorem lab_material :
    letI := p.params
    lab (material p P T) y = Qrom.Graph.labels (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed)
      fun s ↦ bitsEquiv 256 (out256 (y (lastR s.1))) := by
  let _ : Params := p.params
  funext c
  unfold lab Qrom.Graph.labels
  by_cases h : active c
  · rw [material_active p P T c h, dite_eq_left h]
    exact ((bitsEquiv 256).symm_apply_apply _).symm
  · rw [material_inactive p P T c h, dite_eq_right h]
    rfl

/-- The root bytes of the coordinates: the truncated last output rate of the top root's path. -/
noncomputable def rootBytes : Bytes :=
  letI := p.params
  bytesLE hashBytes (truncateHash (out256 (y (lastR Qrom.Graph.rootPos))))

/-- **The root of the key at the actual permutation is a function of `y` alone.** -/
theorem root_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z) :
    letI := p.params
    Stopped.root p (publicH (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
      P T = rootBytes p y := by
  let _ : Params := p.params
  set σ := toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)
  have len := length_withBases (publicH_length σ) Stopped.zeroBases
  have hk := leanSphincs.Quantum.Codec.keygen_seed (Wots.hashesAgree len P T) zeros
  have hroot : Stopped.root p (publicH σ) P T = bytesLE hashBytes
      (QuantumClassification.fixedKeys (Wots.keccakTable (withBases (publicH σ) Stopped.zeroBases))
        (Wots.shakeTable P T) Wots.privSeed).2.root := by
    show (Gen.keygen (hashes (withBases (publicH σ) Stopped.zeroBases) P zeros T) zeros.toList
      p.b).run.2.root = _
    rw [hk]
    rfl
  rw [hroot, fixedKeys_root _ _ _ _ (consistent_material p P T π y hf t Stopped.zeroBases)
    (boundary_material p P T y)]
  have hl : lab (material p P T) y Qrom.Graph.rootPos = out256 (y (lastR Qrom.Graph.rootPos)) := by
    unfold lab
    rw [material_active p P T _ Qrom.Graph.active_rootPos]
    rfl
  rw [hl]
  rfl

/-- **The public key runtime 1 announces**, for both profiles: `P ‖ root(y) ‖ surrogate nodes`,
for every `t` and every bases. -/
theorem honestAt_pk
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) :
    letI := p.params
    (honestAt p P T R (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π))).pk =
      P.toList ++ rootBytes p y ++ (Surrogates.nodes p T).flatten := by
  let _ : Params := p.params
  show (detached p _ P T zeroBases).pk ++ _ = _
  rw [Qrom.Graph.pk_eq p P T (publicH_length _) zeroBases, root_material p P T π y hf t]

/-- The key the read game's key generation returns, before the surrogate nodes are appended. -/
theorem keyProg_pk
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z) :
    letI := p.params
    ((keyProg p P T).eval
      (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π))).1 =
      P.toList ++ rootBytes p y := by
  let _ : Params := p.params
  have h := (eval_keyProg_fst p P T _ zeroBases).trans (honestAt_pk p P T π y hf t zeroBases)
  exact List.append_cancel_right h

end material

/-- The automated profile announces `P ‖ root(y)`. -/
theorem honestAt_pk_automated (P : Word) (T : Table) (π : Equiv.Perm (X × Z))
    (y : @Round Profile.automated.params → X) {f : JointKey}
    (hf : Function.Injective (@capAt Profile.automated.params (material .automated P T) π y f))
    (t : SpongeKeys X Z) (R : Bases) :
    letI := Profile.automated.params
    (honestAt .automated P T R
      (toKeccak (spongePerm (overwrite (frozen (material .automated P T) π y f) t) π))).pk =
      P.toList ++ rootBytes .automated y := by
  rw [honestAt_pk .automated P T π y hf t R, Surrogates.empty, List.flatten_nil, List.append_nil]

end leanSphincs.QuantumGame.Qrpm.GraphLabels
