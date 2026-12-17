module

public import Proof.Quantum.StaticWave.WotsCongr
public import Proof.Quantum.Truncation.Generated
public import Proof.Quantum.Stopped.Bytes

@[expose] public section

/-!
# The WOTS+C static cutoff at the private material

After decoupling (`Qrom.privateWin`, `Qrpm.privateWin`), the honest algorithms are
`Private.detached p G P T R`: the byte-level scheme at the hashes `hashes (withBases G R) P zeros T`,
with the public Keccak-256 `G`, the private expansion material `P, T` and the private bases `R`.
These are the proofs' two fixed functions `keccakTable` (Keccak-256) and `shakeTable` (SHAKE256)
(`hashesAgree`) at the seed `privSeed`, so the analysis of `Truncation` applies to the private
signer itself.

* `Bad p G P T`: some active WOTS+C key (`Selection.activeKeys`) finds no counter among its first
  `2^19` (`Selection.selectionCutoff`) for its canonical message. It is a property of the public `G`
  and the material, not of the bases: `bad_withBases` (the bases change only `112`-byte inputs).
* **Truncated agreement** (`detached_sign_eq`): off `Bad`, under the window condition of the actual
  root (the condition of `Stopped.Digest.detached`), the private signer returns the encoded
  analysis signer (`Truncation.analysisSign`: `2^19` counters per key, `scanCutoff p` randomizers),
  for every message and every bases `R`. For the automated profile no window condition is needed
  (`detached_sign_eq_automated`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave.Wots

open Spec Private Concrete Seeded Security leanSphincs.Quantum

theorem resize_take (x : Bytes) {l n : ℕ} (h : l ≤ n) : (resize x n).take l = resize x l := by
  simp only [resize, List.take_append, List.take_take, List.length_take, List.take_replicate,
    Nat.min_eq_left h]
  congr 2
  omega

/-- The proofs' seed of the private game: the honest SHAKE inputs end in 32 zero bytes. -/
def privSeed : MasterSeed := decSeed zeros

theorem encSeed_privSeed : encSeed privSeed = zeros.toList := encSeed_decSeed zeros

section Tables

variable [Params]

/-- The proofs' Keccak-256 table of a byte-level hash. -/
def keccakTable (G : Hash) : QueryImpl HashSpec Id := fun x ↦ ofBytesLE 32 (G x)

/-- The proofs' SHAKE256 table of the private expansion material. -/
def shakeTable (P : Word) (T : Table) : HashInput → ShakeOutput :=
  fun x ↦ ofBytesLE shakeBytes (expansion P zeros T x shakeBytes)

/-- The private hashes are the two fixed functions of the proofs. -/
theorem hashesAgree {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word) (T : Table) :
    HashesAgree (hashes G P zeros T) (keccakTable G) (shakeTable P T) := by
  refine ⟨fun x ↦ (bytesLE_ofBytesLE (len x)).symm, fun x l hl ↦ ?_⟩
  show expansion P zeros T x l =
    (bytesLE shakeBytes (ofBytesLE shakeBytes (expansion P zeros T x shakeBytes))).take l
  have hlen : (expansion P zeros T x shakeBytes).length = shakeBytes := length_resize ..
  rw [bytesLE_ofBytesLE hlen, expansion, expansion, resize_take _ hl]

theorem keccakTable_congr {G G' : Hash} {x : HashInput} (h : G x = G' x) :
    keccakTable G x = keccakTable G' x := by
  show ofBytesLE 32 (G x) = ofBytesLE 32 (G' x)
  rw [h]

theorem keccakTable_withBases (G : Hash) (R : Bases) {x : HashInput} (hx : x.length ≠ 112) :
    keccakTable (withBases G R) x = keccakTable G x :=
  keccakTable_congr (by simp [withBases, hx])

end Tables

/-- **The WOTS+C bad event of a private world.** Some key on the path of a kept instance finds no
counter among its first `2^19` for what it signs. -/
def Bad (p : Profile) (G : Hash) (P : Word) (T : Table) : Prop :=
  letI := p.params
  letI : ShakeTable := ⟨shakeTable P T⟩
  ¬Selection.WotsGood (keccakTable G) (Truncation.fixedParameter privSeed) privSeed

/-- The private bases do not change the bad event. -/
theorem bad_withBases (p : Profile) (G : Hash) (R : Bases) (P : Word) (T : Table) :
    Bad p (withBases G R) P T ↔ Bad p G P T := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  exact not_congr (wotsGood_congr _ _ fun x hx ↦ keccakTable_withBases G R hx)

/-! ### The honest key and the window condition -/

section Key

variable (p : Profile) {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word) (T : Table) (R : Bases)
include len

/-- The typed key of the private signer at the bases `R`. -/
abbrev typedKey (p : Profile) (G : Hash) (P : Word) (T : Table) (R : Bases) :=
  letI := p.params
  letI : ShakeTable := ⟨shakeTable P T⟩
  Truncation.generatedKey privSeed (keccakTable (withBases G R))

theorem length_root : (Stopped.root p G P T).length = N :=
  (Stopped.key_spec p len P T Stopped.zeroBases).2.2.2.2.2

/-- The private key is the encoding of the typed key, at every bases `R`. -/
theorem key_eq :
    Stopped.key p G P T = @encSecretKey p.params p.b (typedKey p G P T R) := by
  have hk := keygen_bridge p (hashes (withBases G R) P zeros T) _ _
    (@hashesAgree p.params _ (length_withBases len R) P T) privSeed
  rw [encSeed_privSeed] at hk
  rw [← (Stopped.key_spec p len P T R).1]
  exact congrArg (fun k ↦ (Id.run k).2) hk

theorem root_eq : Stopped.root p G P T =
    (letI := p.params; bytesLE hashBytes (typedKey p G P T R).root) := by
  rw [Stopped.root, key_eq p len P T R]
  rfl

theorem parameter_eq : P.toList =
    (letI := p.params; bytesLE hashBytes (typedKey p G P T R).parameter) := by
  have h := congrArg SecretKey.P (key_eq p len P T R)
  rw [(Stopped.key_spec p len P T R).2.2.1] at h
  exact h

/-- The byte-level window condition of `Stopped.Digest.detached` is the typed window condition of
the typed key, under the private signer's own table. -/
theorem windowsGood_of_windowHit
    (hw : Windows.WindowHit (hashes G P zeros T) P.toList (Stopped.root p G P T) p.b
      (Stopped.limit p)) :
    letI := p.params
    letI : ShakeTable := ⟨shakeTable P T⟩
    Truncation.WindowsGood (keccakTable (withBases G R)) (typedKey p G P T R).parameter
      (typedKey p G P T R).root (Truncation.scanCutoff p) := by
  have hL : Stopped.limit p = Truncation.scanCutoff p := by cases p <;> rfl
  refine Truncation.windowsGood_of_windowHit_profile p (hashes (withBases G R) P zeros T) _ _
    (@hashesAgree p.params _ (length_withBases len R) P T) _ _ _ ?_
  rw [← parameter_eq p len P T R, ← root_eq p len P T R, ← hL]
  rw [Windows.windowHit_iff] at hw ⊢
  intro m hm r hr
  obtain ⟨k, hk, hl⟩ := hw m hm r hr
  refine ⟨k, hk, ?_⟩
  have hlen : (Windows.hmsgInput ((r + k) % 2 ^ (8 * N)) P.toList (Stopped.root p G P T) m).length
      ≠ 112 := by
    rw [Stopped.Wire.length_hmsgInput, Vector.length_toList, length_root p len P T, hm]
    decide
  change Windows.Lands p.b (withBases G R _)
  rw [(show ∀ y : Bytes, y.length ≠ 112 → withBases G R y = G y from
    fun y hy ↦ by simp [withBases, hy]) _ hlen]
  exact hl

end Key

/-! ### Truncated agreement -/

theorem run_eq {α : Type} (x : Id α) : Id.run x = x := rfl

/-- The private signer signs with the fixed honest key of `Stopped`, at every bases. -/
theorem detached_sign_run (p : Profile) {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word)
    (T : Table) (R : Bases) (m : Req) :
    (detached p G P T R).sign m =
      (Gen.sign (hashes (withBases G R) P zeros T) (Stopped.key p G P T) m.toList).run := by
  show (Gen.sign (hashes (withBases G R) P zeros T)
    (Gen.keygen (hashes (withBases G R) P zeros T) zeros.toList p.b).run.2 m.toList).run = _
  rw [(Stopped.key_spec p len P T R).1]

/-- Off the bad event, the typed key of the private signer has good WOTS+C keys. -/
theorem wotsGood_typedKey (p : Profile) {G : Hash} (P : Word) (T : Table) (R : Bases)
    (hb : ¬Bad p G P T) :
    letI := p.params
    letI : ShakeTable := ⟨shakeTable P T⟩
    Selection.WotsGood (keccakTable (withBases G R)) (typedKey p G P T R).parameter
      (typedKey p G P T R).seed := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  rw [typedKey, Truncation.generated_parameter, Truncation.generated_seed]
  exact not_not.mp ((bad_withBases p G R P T).not.mpr hb)

/-- **Truncated agreement.** Off the WOTS+C bad event and under the window condition of the actual
root, the private signer returns the encoded analysis signer, for every message and bases. -/
theorem detached_sign_eq (p : Profile) {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word)
    (T : Table) (R : Bases) (hb : ¬Bad p G P T)
    (hw : Windows.WindowHit (hashes G P zeros T) P.toList (Stopped.root p G P T) p.b
      (Stopped.limit p)) (m : Req) :
    (detached p G P T R).sign m =
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (evalWithAnswerFn (keccakTable (withBases G R)) (Truncation.analysisSign
        (Truncation.scanCutoff p) (typedKey p G P T R) (decMessage m)
          : OracleComp HashSpec (Option Signature))).map encSignature := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  have hH := @hashesAgree p.params _ (length_withBases len R) P T
  have hgood : Truncation.GoodTable (keccakTable (withBases G R)) (typedKey p G P T R)
      (Truncation.scanCutoff p) :=
    ⟨wotsGood_typedKey p P T R hb, windowsGood_of_windowHit p len P T R hw⟩
  have hs := Truncation.sign_eq_analysisSign p (hashes (withBases G R) P zeros T) _ _ hH privSeed
    (decMessage m) hgood
  rw [encMessage_decMessage] at hs
  rw [detached_sign_run p len P T R m, key_eq p len P T R, run_eq]
  exact hs

/-- The automated profile needs no window condition. -/
theorem detached_sign_eq_automated {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word)
    (T : Table) (R : Bases) (hb : ¬Bad .automated G P T) (m : Req) :
    (detached .automated G P T R).sign m =
      letI := Profile.automated.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (evalWithAnswerFn (keccakTable (withBases G R)) (Truncation.analysisSign
        (Truncation.scanCutoff .automated) (typedKey .automated G P T R) (decMessage m)
          : OracleComp HashSpec (Option Signature))).map encSignature :=
  detached_sign_eq .automated len P T R hb (Stopped.windowHit_limit_automated _ _ _) m

end leanSphincs.QuantumGame.StaticWave.Wots

end
