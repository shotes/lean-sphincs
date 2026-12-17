module

public import Proof.Qrpm.Assembly.GraphLabels

@[expose] public section

/-!
# Runtime 1 without key generation

In `Core.graphWin` the read game `readGame` first runs the honest key generation through runtime
1's read ports (`compile (keccakRead π U) (keyProg p P T)`): the whole top tree of `2^b` WOTS+C
keys, the kept nodes and the root. On the physical mask `Function.Injective (capAt M π y f)` of
`graphWin`, at `M = material p P T`, the whole key pair is already fixed by the coordinates `y`:

* `fixedKeys_kept`: the kept nodes of the typed key are the labels of the top tree's kept nodes;
* `key_material`: the byte secret key at the actual permutation of runtime 1, for every `t`, is
  `skOf p P T y = ⟨0^32, P, 0^32, rootBytes p y, b, keptBytes p P T y, nodes p T⟩`, all of whose
  fields are functions of `P`, `T` and `y` only.

`keyGame p P T R π y b` is runtime 1's game with **no key generation**: it starts from the known
`P`, `rootBytes p y` and the announced surrogate list, signs with the fixed key `skOf p P T y`
(so every stopped-scan digest address is `addr P (rootBytes p y) m r`, fixed before the game,
`scan_read`) and verifies against `P ‖ rootBytes p y`.

* `win_eq_keyGame`: against fixed functions `overwrite (frozen M π y f) t`, it has the winning law
  of the actual game (`winOf_eq_gameOf`), for every adversary and both profiles;
* `runtime1_eq_keyGame`: on the mask, runtime 1 with the frozen cells runs `readGame` and
  `keyGame` with equal winning mass (`read_port_eq_classical_read`);
* `graphWin_eq_keyWin`: `graphWin m₀ p a = keyWin m₀ p a` exactly, and `rpmWin_le_keyWin`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphKey

open Paths Core GraphLabels Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Completeness _root_.Quantum _root_.Quantum.Sponge
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The kept nodes of the key -/

section typed

variable [Params] (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

/-- The label of the top tree's node `(z, i)` (level `z`, index `i`). -/
noncomputable def keptLab (L : CanonicalGraphLabels) (z i : ℕ) : HashOutput :=
  if h : z ≤ maxLayerHeight ∧ i < 2 ^ maxLayerHeight then
    L (GraphCorrectness.treePosition topLayer rootTree z h.1 ⟨i, h.2⟩) else 0

/-- **The kept nodes of the key are labels.** For consistent labels, every kept node of the top
tree that key generation stores is the truncated label of its tree position. -/
theorem fixedKeys_kept (F : QueryImpl HashSpec Id) (L : CanonicalGraphLabels)
    (hc : letI : ShakeTable := ⟨Tt⟩
      GraphCorrectness.Consistent F (Qrom.Graph.parT Tt seed) seed L)
    {z i : ℕ} (hz : z ≤ keptHeight topLayer) (hi : i < 2 ^ (keptHeight topLayer - z)) :
    (QuantumClassification.fixedKeys F Tt seed).2.kept z i = truncateHash (keptLab L z i) := by
  let _ : ShakeTable := ⟨Tt⟩
  have hKL := Completeness.keptHeight_le topLayer
  have hLM := layerHeight_le topLayer
  have hp1 : 2 ^ (keptHeight topLayer - z) ≤ 2 ^ (layerHeight topLayer - z) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ (layerHeight topLayer - z) ≤ 2 ^ maxLayerHeight :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hb : z ≤ maxLayerHeight ∧ i < 2 ^ maxLayerHeight := ⟨by omega, by omega⟩
  have hdiv : i / 2 ^ (keptHeight topLayer - z) = 0 := Nat.div_eq_of_lt hi
  have hk : evalWithAnswerFn F (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tt⟩) seed) = QuantumClassification.fixedKeys F Tt seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
      (Rpm.idHash F) (Rpm.idShake Tt) (Rpm.tableEvalHom F Tt) seed
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey F seed _ (eval_deriveKeys F seed) _ rfl,
    keyParameter_shakePrefix, keptLab, dite_eq_left hb]
  refine (eval_treeNodes_snd F _ topLayer rootTree seed _ 0 z i hz hdiv).trans ?_
  exact (GraphCorrectness.tree_value_below F (Qrom.Graph.parT Tt seed) seed L hc topLayer rootTree
    treeActive_rootTree z hb.1 hz ⟨i, hb.2⟩ (lt_of_lt_of_le hi hp1) hdiv).symm

end typed

/-! ## The key pair from the coordinates -/

section material

variable (p : Profile) (P : Word) (T : Table)

theorem keptHeight_top : @keptHeight p.params (@topLayer p.params) = p.b := by
  cases p <;> rfl

/-- The kept part of the top tree, read off the coordinates' labels. -/
noncomputable def keptBytes (y : @Round p.params → X) : List (List Bytes) :=
  letI := p.params
  (List.range (p.b + 1)).map fun z ↦ (List.range (2 ^ (p.b - z))).map fun i ↦
    bytesLE hashBytes (truncateHash (keptLab (lab (material p P T) y) z i))

/-- **The secret key of the coordinates**: every field is fixed by `P`, `T` and `y`. -/
noncomputable def skOf (y : @Round p.params → X) : SecretKey :=
  ⟨zeros.toList, P.toList, zeros.toList, rootBytes p y, p.b, keptBytes p P T y,
    Surrogates.nodes p T⟩

/-- The private key is the encoding of the typed key of the fixed functions. -/
theorem key_eq_enc {G : Hash} (len : ∀ x, (G x).length = 32) :
    letI := p.params
    Stopped.key p G P T = encSecretKey p.b (QuantumClassification.fixedKeys
      (Wots.keccakTable (withBases G Stopped.zeroBases)) (Wots.shakeTable P T) Wots.privSeed).2 := by
  let _ : Params := p.params
  have hk := leanSphincs.Quantum.Codec.keygen_seed
    (Wots.hashesAgree (length_withBases len Stopped.zeroBases) P T) zeros
  show (Gen.keygen (hashes (withBases G Stopped.zeroBases) P zeros T) zeros.toList p.b).run.2 = _
  rw [hk]
  rfl

theorem secretKey_eq {K : SecretKey} {S P' prf root : Bytes} {b : ℕ} {kept : List (List Bytes)}
    {sur : List Bytes} (h1 : K.S = S) (h2 : K.P = P') (h3 : K.prf = prf) (h4 : K.root = root)
    (h5 : K.b = b) (h6 : K.kept = kept) (h7 : K.surrogates = sur) :
    K = ⟨S, P', prf, root, b, kept, sur⟩ := by
  cases K
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

variable (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) {f : JointKey}

/-- **The key at the actual permutation of runtime 1 is `skOf p P T y`**, for every `t`. -/
theorem key_material
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z) :
    letI := p.params
    Stopped.key p (publicH (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
      P T = skOf p P T y := by
  let _ : Params := p.params
  set σ := toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)
  obtain ⟨-, hS, hP, hprf, hb, -⟩ := Stopped.key_spec p (publicH_length σ) P T Stopped.zeroBases
  have hK : keptHeight topLayer = p.b := keptHeight_top p
  have hkept : (Stopped.key p (publicH σ) P T).kept = keptBytes p P T y := by
    rw [key_eq_enc p P T (publicH_length σ)]
    refine List.map_congr_left fun z hz ↦ List.map_congr_left fun i hi ↦ ?_
    have hz' := List.mem_range.mp hz
    have hi' := List.mem_range.mp hi
    rw [fixedKeys_kept _ _ _ _ (consistent_material p P T π y hf t Stopped.zeroBases)
      (by omega) (by rw [hK]; exact hi')]
  exact secretKey_eq hS hP hprf (root_material p P T π y hf t) hb hkept
    (Surrogates.keygen_nodes p _ P T Stopped.zeroBases)

end material

/-! ## The game without key generation -/

section game

variable {A : Type} [Fintype A] [DecidableEq A] (p : Profile) (P : Word) (T : Table) (R : Bases)
  (π : Equiv.Perm (X × Z)) (y : @Round p.params → X)

/-- **Runtime 1's game with no key generation.** The announced key `P ‖ rootBytes p y ‖ nodes`,
the signer of the fixed key `skOf p P T y` (the stopped scan reads the fixed addresses
`addr P (rootBytes p y) m r`), the verifier of `P ‖ rootBytes p y`. -/
noncomputable def keyGame (b : Adversary Ports) : QComp (hwReadSpec X Z A) U U (Output × Bool) :=
  gameOf (QuantumComp₂.pure ())
    (fun _ ↦ P.toList ++ rootBytes p y ++ (Surrogates.nodes p T).flatten)
    (fun _ m B ↦ compile (keccakRead π B) (signProg p P T (skOf p P T y) m (base (R m))))
    (fun _ g ↦ compile (keccakRead π U) (verifyProg P T (P.toList ++ rootBytes p y) g))
    ((simCompiler π).compile b)

/-- Every stopped-scan read of `keyGame` is at an address fixed before the game. -/
theorem scan_read (d : Digest.Cell) :
    readProg P (skOf p P T y).root d =
      ofBytesLE 32 <$> keccakProg (addr P.toList (rootBytes p y) d.1 d.2) := rfl

variable {f : JointKey}

/-- **Fixed functions.** Against `overwrite (frozen M π y f) t` on the mask, the key-free game has
the winning law of the actual game. -/
theorem win_eq_keyGame
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (m₀ : A) (b : Adversary Ports) :
    letI := p.params
    win (rpmAction (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
        (honestAt p P T R (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
        b =
      (letI : MeasurableSpace (Output × Bool) := ⊤;
      (spongeFnReadRuntime X Z t (frozen (material p P T) π y f) m₀).evalDist₂ .instruments
        (keyGame p P T R π y b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  let _ : Params := p.params
  set W := frozen (material p P T) π y f
  set σ := toKeccak (spongePerm (overwrite W t) π)
  have hsk : ((keyProg p P T).eval σ).2 = skOf p P T y :=
    (eval_keyProg_snd p P T σ).trans (key_material p P T π y hf t)
  have hpk : ((keyProg p P T).eval σ).1 = P.toList ++ rootBytes p y := keyProg_pk p P T π y hf t
  have hs (m : Req) : (signProg p P T (skOf p P T y) m (base (R m))).eval σ =
      (honestAt p P T R σ).sign m := by
    rw [← hsk]
    exact eval_signProg p P T σ R m
  have hv (g : F) : (verifyProg P T (P.toList ++ rootBytes p y) g).eval σ =
      (honestAt p P T R σ).verify g := by
    rw [← hpk]
    exact eval_verifyProg p P T σ R g
  rw [rpmAction_toKeccak, ← win_simulate (overwrite W t) π]
  have hc := fun B ↦ readsFrom_keccakRead t W m₀ π B
  exact winOf_eq_gameOf t W m₀ _ _ _ _ _ (honestAt p P T R σ) ()
    (honestAt_pk p P T π y hf t R).symm (readsFrom_pure m₀ ())
    (fun m B ↦ (hs m) ▸ readsFrom_compile _ _ (hc B) _)
    (fun g ↦ (hv g) ▸ readsFrom_compile _ _ (hc U) _)

/-- **Runtime 1 needs no key generation**: on the mask, with the frozen cells hardwired, the read
game and the key-free game have the same winning mass. -/
theorem runtime1_eq_keyGame
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (m₀ : A)
    (b : Adversary Ports) :
    letI := p.params;
    (letI : MeasurableSpace (Output × Bool) := ⊤;
      (spongeHardwiredReadRuntime X Z (frozen (material p P T) π y f) m₀).evalDist₂ .instruments
        (readGame p P T R π b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) =
    (letI : MeasurableSpace (Output × Bool) := ⊤;
      (spongeHardwiredReadRuntime X Z (frozen (material p P T) π y f) m₀).evalDist₂ .instruments
        (keyGame p P T R π y b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  let _ : Params := p.params
  rw [← avg_eq_runtime1_hw, ← avg_evalDist₂_spongeFnReadRuntime]
  exact avg_congr fun t ↦ win_eq_keyGame p P T R π y hf t m₀ b

end game

section win

variable {A : Type} [Fintype A] [DecidableEq A] (m₀ : A) (p : Profile)

/-- The runtime-1 mass of the key-free game on the mask. -/
noncomputable def keyWin (a : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun R : Bases ↦
    avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (Function.Injective (capAt (material p P T) π y f)) *
        (spongeHardwiredReadRuntime X Z (frozen (material p P T) π y f) m₀).evalDist₂ .instruments
          (keyGame p P T R π y a) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}

/-- **Key generation eliminated, exactly**, for every adversary and both profiles. -/
theorem graphWin_eq_keyWin (a : Adversary Ports) : graphWin m₀ p a = keyWin m₀ p a := by
  let _ : Params := p.params
  unfold graphWin keyWin
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ avg_congr fun π ↦
    avg_congr fun y ↦ avg_congr fun f ↦ ?_
  dsimp only
  by_cases hf : Function.Injective (capAt (material p P T) π y f)
  · exact congrArg (_ * ·) (runtime1_eq_keyGame p P T R π y hf m₀ a)
  · rw [flag_false hf, zero_mul, zero_mul]

variable {q : ℕ}

/-- The public QRPM game against the key-free runtime-1 game. -/
theorem rpmWin_le_keyWin {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b q p.limit ∧ rpmWin p a ≤
      ((keyWin m₀ p b + (2^358)⁻¹ + windowLoss p) ^ (2⁻¹ : ℝ) +
        (8*q + 2^34) / 2^128) ^ 2 := by
  obtain ⟨b, hb, h⟩ := rpmWin_le_runtime1 m₀ p ha
  exact ⟨b, hb, by rwa [graphWin_eq_keyWin] at h⟩

end win

end leanSphincs.QuantumGame.Qrpm.GraphKey
