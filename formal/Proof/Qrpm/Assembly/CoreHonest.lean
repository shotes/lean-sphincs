module

public import Proof.Qrpm.Assembly.CoreProg
public import Proof.Qrpm.Exposure
public import Proof.Quantum.StaticWave.Experiment

@[expose] public section

/-! # The honest algorithms of the stopped experiment as permutation programs

`StaticWave.boundedHonest p H P T R` at `H = publicH σ` (the private expansion tables, the private
randomizer bases `R`, the bounded stopped scan of the `H_msg` window and the signer after it) is
computed by adaptive classical calls of `σ` alone: `keyProg`, `signProg`, `verifyProg` evaluate at
`σ` to its key pair, replies and verifier (`eval_keyProg`, `eval_signProg`, `eval_verifyProg`).
Only `Keccak-256` inputs other than 112 bytes call the permutation; the 112-byte `PRF_msg` inputs
and the SHAKE expansion are answered by the private tables, as in `Private.detached`. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open Spec Model Private Stopped StaticWave

/-- The hashes of `Private.detached` as permutation programs. -/
def hashesP (R : Bases) (P : Word) (T : Table) : Hashes PermProg where
  keccak256 x := if hx : x.length = 112 then
      Pure.pure ((R (vec (x.drop 72) (by rw [List.length_drop, hx]; rfl))).toList ++
        List.replicate 12 0)
    else keccakProg x
  shake256 x n := Pure.pure (expansion P zeros T x n)

theorem hashLifts (σ : Permutation) (R : Bases) (P : Word) (T : Table) :
    HashLifts σ (hashesP R P T) (hashes (withBases (publicH σ) R) P zeros T) where
  keccak256 x := by
    unfold hashesP hashes withBases
    dsimp only
    split
    · rfl
    · exact lifts_keccakProg σ x
  shake256 _ _ := rfl

/-- One stopped-scan read: the digest of the `H_msg` input of a cell. -/
def readProg (P : Word) (root : Bytes) (d : Digest.Cell) : PermProg HashOutput :=
  ofBytesLE 32 <$> keccakProg (addr P.toList root d.1 d.2)

/-- The stopped scan as a program: every visited cell is read, the last one included. -/
def grindProg {D Y : Type} (hit : Y → Bool) (read : D → PermProg Y) :
    List D → PermProg (List (D × Y))
  | [] => Pure.pure []
  | d :: ds => do
    let y ← read d
    if hit y then Pure.pure [(d, y)] else ((d, y) :: ·) <$> grindProg hit read ds

theorem eval_grindProg {D Y : Type} (σ : KeccakState → KeccakState) (hit : Y → Bool)
    (read : D → PermProg Y) (ds : List D) :
    (grindProg hit read ds).eval σ = grindR hit (fun d ↦ (read d).eval σ) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [grindProg, Prog.eval_bind, grindR]
    by_cases h : hit ((read d).eval σ)
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [Prog.eval_map, ih]

/-- The signer after the randomizer search, as `Stopped.cont`. -/
def contProg (H : Hashes PermProg) (sk : SecretKey) : Bytes × ℕ × List ℕ → PermProg (Option Bytes)
  | (R, index, indices) => do
    let (tree, leaf) := position index 0
    let (M, fors) ← Gen.forsSign H sk.P sk.S tree leaf indices
    let some (sig0, M) ← Gen.signLayer H sk index 0 M | Pure.pure none
    let some (sig1, M) ← Gen.signLayer H sk index 1 M | Pure.pure none
    let some (sig2, _) ← Gen.signLayer H sk index 2 M | Pure.pure none
    Pure.pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

theorem eval_contProg {σ : KeccakState → KeccakState} {H : Hashes PermProg} {G : Hashes Id}
    (h : HashLifts σ H G) (sk : SecretKey) (r : Bytes × ℕ × List ℕ) :
    (contProg H sk r).eval σ = cont G sk r := by
  obtain ⟨R, index, indices⟩ := r
  unfold contProg cont
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (Gen.lifts_forsSign h _ _ _ _ _).bind fun ⟨_, _⟩ ↦
    (Gen.lifts_signLayer h _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => Lifts.of_pure _
      | some (_, _) => (Gen.lifts_signLayer h _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => Lifts.of_pure _
          | some (_, _) => (Gen.lifts_signLayer h _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => Lifts.of_pure _
              | some (_, _) => Lifts.of_pure _

/-- The key pair of the honest key generation. The adversary also gets the announced
surrogate suffix (`Surrogates.reveal`); the verifier uses the key without it. -/
def keyProg (p : Profile) (P : Word) (T : Table) : PermProg (Bytes × SecretKey) :=
  Gen.keygen (hashesP zeroBases P T) zeros.toList p.b

/-- The signer after the scan; `none` on exhaustion. -/
def finishProg (P : Word) (T : Table) (sk : SecretKey) :
    Option (Digest.Cell × HashOutput) → PermProg Resp
  | none => Pure.pure none
  | some z => contProg (hashesP zeroBases P T) sk
      (out (addr P.toList sk.root z.1.1 z.1.2, bytesLE 32 z.2))

/-- The reply to `m` from the base `b`: the bounded stopped scan of the window, then the signer. -/
def signProg (p : Profile) (P : Word) (T : Table) (sk : SecretKey) (m : Req) (b : Base) :
    PermProg Resp := do
  let tr ← grindProg (@landedHit p.params ∘ id) (readProg P sk.root)
    (window (Prod.mk m) b (limit p))
  finishProg P T sk (accepted (@landedHit p.params ∘ id) tr)

/-- The verifier against the unannounced key. -/
def verifyProg (P : Word) (T : Table) (pk : Bytes) (f : F) : PermProg Bool :=
  Gen.verify (hashesP zeroBases P T) pk f.1.toList f.2

variable (p : Profile) (P : Word) (T : Table) (σ : Permutation)

theorem eval_keygen :
    (Gen.keygen (hashesP zeroBases P T) zeros.toList p.b).eval σ =
      (Gen.keygen (hashes (withBases (publicH σ) zeroBases) P zeros T) zeros.toList p.b).run :=
  Gen.lifts_keygen (hashLifts σ zeroBases P T) _ _

theorem eval_keyProg_snd : ((keyProg p P T).eval σ).2 = key p (publicH σ) P T := by
  rw [keyProg, eval_keygen]
  rfl

theorem eval_keyProg_fst (R : Bases) :
    ((keyProg p P T).eval σ).1 ++ (Surrogates.nodes p T).flatten =
      (Surrogates.reveal p T (boundedHonest p (publicH σ) P T R)).pk := by
  rw [keyProg, eval_keygen]
  rfl

theorem eval_verifyProg (R : Bases) (f : F) :
    (verifyProg P T ((keyProg p P T).eval σ).1 f).eval σ =
      (Surrogates.reveal p T (boundedHonest p (publicH σ) P T R)).verify f := by
  rw [keyProg, eval_keygen, verifyProg]
  exact Gen.lifts_verify (hashLifts σ zeroBases P T) _ _ _

theorem eval_finishProg (o : Option (Digest.Cell × HashOutput)) :
    (finishProg P T (key p (publicH σ) P T) o).eval σ =
      finish p (publicH σ) P T (o.map (Digest.pair p (publicH σ) P T id)) := by
  cases o with
  | none => rfl
  | some z =>
    have hpair : Digest.pair p (publicH σ) P T id z =
        (addr P.toList (key p (publicH σ) P T).root z.1.1 z.1.2, bytesLE 32 z.2) := rfl
    rw [Option.map_some, hpair, finish, Option.bind_some, finishProg]
    exact eval_contProg (hashLifts σ zeroBases P T) _ _

theorem eval_signProg (R : Bases) (m : Req) :
    (signProg p P T ((keyProg p P T).eval σ).2 m (base (R m))).eval σ =
      (Surrogates.reveal p T (boundedHonest p (publicH σ) P T R)).sign m := by
  have hr : (fun d ↦ (readProg P (key p (publicH σ) P T).root d).eval σ) =
      Digest.read p (publicH σ) P T := funext fun d ↦ by
    exact (Prog.eval_map (σ : KeccakState → KeccakState) (ofBytesLE 32 : Bytes → HashOutput)
      _).trans (congrArg (ofBytesLE 32 : Bytes → HashOutput) (lifts_keccakProg σ _))
  rw [eval_keyProg_snd, signProg, Prog.eval_bind, eval_grindProg, hr, eval_finishProg]
  show _ = ((Digest.engine p (publicH σ) P T id).scan m (base (R m))
    (Digest.read p (publicH σ) P T)).answer
  rw [Engine.scan, Engine.ticket]
  rfl

end leanSphincs.QuantumGame.Qrpm.Core
