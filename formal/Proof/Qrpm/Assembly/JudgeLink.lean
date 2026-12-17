module

public import Proof.Qrpm.Assembly.JudgeCalls
public import Proof.Qrpm.Assembly.JudgeClassify
public import Proof.Qrom.Assembly.LogReadWin

@[expose] public section

/-!
# The typed trace is made of held Keccak-256 runs

The typed verifier's trace (`SignatureWitness.trace`) at a byte hash `G` with 32-byte answers is
the set of byte calls of the byte-call verifier `Gen.verify byteHashes` answered by `G`
(`byteCalls_of_mem_trace`):

* `byteCalls_short`: every byte call of the verifier, along its run with any answers, is of at
  most `842` bytes (`InputCap.verify_calls_inRange`, through the calls program `callProgHashes`,
  run once as recorded hash calls and once as byte calls).
* `verifyOC_eq_readRun`: the digest-oracle verifier `verifyOC` is the byte-call verifier with each
  call read at its address (`readRun`, a map of monads), so its read log is made of the addresses
  of its byte calls (`log_readRun`).
* `addrDigests G`: a digest oracle that holds `G x` at the address of every input of at most `842`
  bytes; the typed trace at `G` is the one of the oracle (`trace_addrDigests`), whose reads are the
  trace (`Qrom.Assembly.verifyOC_log`); addresses are injective on short inputs.

At `G = publicH σ`, the byte answers are those of the Keccak program (`lifts_keccakProg`), so every
input of the typed trace has a held run of `keccakProg` along a held verifier run (`held_trace`), in
particular in the shadow world of the judge (`held_trace_shadow`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Shadow Spec Private Stopped
  Paths GraphLabels GraphRuntime.Staged.Pruning
open OracleComp OracleSpec

/-! ## Byte calls are short -/

section Short

open leanSphincs.Quantum.InputCap (Call Logged verify_calls_inRange)

/-- The byte hashes answering Keccak-256 by `ψ` and SHAKE256 by `[]`. -/
def answerHashes (ψ : Bytes → Bytes) : Hashes Id := ⟨ψ, fun _ _ ↦ []⟩

/-- The hash calls as single program calls. -/
def callProgHashes : Hashes (Prog Call Bytes) where
  keccak256 x := Prog.query (.keccak x)
  shake256 x L := Prog.query (.shake x L)

/-- Answer every call by `ans`, recording the calls in order. -/
def loggedRun (ans : Call → Bytes) {α : Type} : Prog Call Bytes α → Logged α
  | .pure a => (a, [])
  | .call c k => ((loggedRun ans (k (ans c))).1, c :: (loggedRun ans (k (ans c))).2)

theorem natural_loggedRun (ans : Call → Bytes) :
    Natural (fun α (c : Prog Call Bytes α) ↦ loggedRun ans c) := by
  refine ⟨fun _ ↦ rfl, fun c f ↦ ?_⟩
  induction c with
  | pure a => rfl
  | call q k ih =>
    show ((loggedRun ans (k (ans q) >>= f)).1, q :: (loggedRun ans (k (ans q) >>= f)).2) = _
    rw [ih]
    rfl

/-- Keccak-256 calls as byte calls; SHAKE256 calls answered by `[]`. -/
def callSub : Call → Prog Bytes Bytes Bytes
  | .keccak x => Prog.query x
  | .shake _ _ => Pure.pure []

/-- The answers `ψ` to Keccak-256 calls, `[]` to SHAKE256 calls. -/
def callAnswer (ψ : Bytes → Bytes) : Call → Bytes
  | .keccak x => ψ x
  | .shake _ _ => []

theorem byteCalls_callSub (ψ : Bytes → Bytes) {α : Type} :
    ∀ (c : Prog Call Bytes α) (x : Bytes), ByteCalls ψ (subst callSub c) x →
      .keccak x ∈ (loggedRun (callAnswer ψ) c).2
  | .pure _, _, h => h.elim
  | .call (.keccak y) k, x, h => by
    change x = y ∨ ByteCalls ψ (subst callSub (k (ψ y))) x at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (byteCalls_callSub ψ (k (ψ y)) x h)
  | .call (.shake _ _) k, x, h => List.mem_cons_of_mem _ (byteCalls_callSub ψ (k []) x h)

theorem verify_byteHashes_eq (pk m sig : Bytes) :
    Gen.verify byteHashes pk m sig = subst callSub (Gen.verify callProgHashes pk m sig) :=
  (natural_verify (natural_subst callSub) callProgHashes pk m sig).symm

theorem verify_logged_eq (ψ : Bytes → Bytes) (pk m sig : Bytes) :
    Gen.verify (leanSphincs.Quantum.InputCap.logged (answerHashes ψ)) pk m sig =
      loggedRun (callAnswer ψ) (Gen.verify callProgHashes pk m sig) :=
  (natural_verify (natural_loggedRun (callAnswer ψ)) callProgHashes pk m sig).symm

/-- **Every byte call of the verifier is of at most `842` bytes**, for any answers. -/
theorem byteCalls_short {ψ : Bytes → Bytes} {pk m sig x : Bytes}
    (h : ByteCalls ψ (Gen.verify byteHashes pk m sig) x) : x.length ≤ 842 := by
  rw [verify_byteHashes_eq] at h
  have hm := byteCalls_callSub ψ _ x h
  rw [← verify_logged_eq] at hm
  exact verify_calls_inRange (answerHashes ψ) pk m sig _ hm

end Short

/-! ## Byte calls as reads of the digest oracle -/

section Read

/-- A digest cell as `32` little-endian bytes. -/
def cellBytes (r : _root_.Quantum.Qrom.DigestResponse) : Bytes := bytesLE 32 ((bitsEquiv 256).symm r)

/-- Read each byte call at its address. -/
def readRun {α : Type} : Prog Bytes Bytes α → OracleComp Qrom.Assembly.RSpec α
  | .pure a => pure a
  | .call x k => liftM (Qrom.Assembly.RSpec.query (address x)) >>= fun r ↦ readRun (k (cellBytes r))

theorem natural_readRun : Natural (fun α (c : Prog Bytes Bytes α) ↦ readRun c) := by
  refine ⟨fun _ ↦ rfl, fun c f ↦ ?_⟩
  induction c with
  | pure a => exact (pure_bind _ _).symm
  | call x k ih =>
    show (liftM (Qrom.Assembly.RSpec.query (address x)) >>= fun r ↦ readRun (k (cellBytes r) >>= f))
      = (liftM (Qrom.Assembly.RSpec.query (address x)) >>= fun r ↦ readRun (k (cellBytes r))) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext fun r ↦ ih _)

theorem mapN_readRun :
    mapN (fun α (c : Prog Bytes Bytes α) ↦ readRun c) byteHashes = Qrom.Assembly.readHashes := by
  refine congrArg₂ Hashes.mk (funext fun x ↦ ?_) rfl
  show (liftM (Qrom.Assembly.RSpec.query (address x)) >>= fun r ↦ pure (cellBytes r)) = _
  exact (map_eq_bind_pure_comp _ _ _).symm

/-- **The digest-oracle verifier reads the byte calls of the byte-call verifier.** -/
theorem verifyOC_eq_readRun (pk : Bytes) (F : QuantumGame.F) :
    Qrom.Assembly.verifyOC pk F = readRun (Gen.verify byteHashes pk F.1.toList F.2) :=
  ((natural_verify natural_readRun byteHashes pk F.1.toList F.2).trans
    (congrArg (fun H ↦ Gen.verify H pk F.1.toList F.2) mapN_readRun)).symm

/-- **Every read of the logged run is the address of a byte call**, when the byte answers are the
cells read. -/
theorem log_readRun (H : Qrom.Digests) (ψ : Bytes → Bytes) {α : Type} :
    ∀ (c : Prog Bytes Bytes α), (∀ x, ByteCalls ψ c x → ψ x = cellBytes (H (address x))) →
      ∀ e ∈ (logRun H (readRun c)).2, ∃ x, ByteCalls ψ c x ∧ address x = e.1
  | .pure _, _, e, he => by cases he
  | .call y k, hψ, e, he => by
    rw [show readRun (.call y k) = liftM (Qrom.Assembly.RSpec.query (address y)) >>= fun r ↦
      readRun (k (cellBytes r)) from rfl, logRun_query_bind] at he
    rw [← hψ y (Or.inl rfl)] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨y, Or.inl rfl, rfl⟩
    · obtain ⟨x, hx, hxe⟩ := log_readRun H ψ (k (ψ y)) (fun x hx ↦ hψ x (Or.inr hx)) e he
      exact ⟨x, Or.inr hx, hxe⟩

end Read

/-! ## A digest oracle of a byte hash -/

section Digests

/-- The address of an input of at most `842` bytes. -/
def shortAddress (x : {x : Bytes // x.length ≤ 842}) : Address := address x.1

theorem shortAddress_injective : Function.Injective shortAddress :=
  fun a b h ↦ Subtype.ext (address_inj a.2 b.2 h)

/-- The digest oracle holding `G x` at the address of each input `x` of at most `842` bytes. -/
noncomputable def addrDigests (G : Hash) : Qrom.Digests := fun a ↦
  bitsEquiv 256 (ofBytesLE 32 (G (@Function.invFun _ _ ⟨⟨[], Nat.zero_le _⟩⟩ shortAddress a).1))

theorem symm_addrDigests (G : Hash) {x : Bytes} (hx : x.length ≤ 842) :
    (bitsEquiv 256).symm (addrDigests G (address x)) = ofBytesLE 32 (G x) := by
  have hi : @Function.invFun _ _ ⟨⟨[], Nat.zero_le _⟩⟩ shortAddress (address x) = ⟨x, hx⟩ :=
    @Function.leftInverse_invFun _ _ ⟨⟨[], Nat.zero_le _⟩⟩ _ shortAddress_injective ⟨x, hx⟩
  unfold addrDigests
  rw [hi, Equiv.symm_apply_apply]

theorem cellBytes_addrDigests {G : Hash} {x : Bytes} (hG : (G x).length = 32)
    (hx : x.length ≤ 842) : cellBytes (addrDigests G (address x)) = G x := by
  unfold cellBytes
  rw [symm_addrDigests G hx]
  exact bytesLE_ofBytesLE hG

/-- The typed trace at `G` (off the bases) is the trace of the digest oracle `addrDigests G`. -/
theorem trace_addrDigests (p : Profile) (G : Hash) (R : Bases) (pk : @PublicKey p.params)
    (m : Message) (σ : @Signature p.params) :
    @Security.SignatureWitness.trace p.params (StaticWave.Wots.keccakTable (withBases G R)) pk m σ =
      @Security.SignatureWitness.trace p.params (Qrom.Assembly.readFn (addrDigests G)) pk m σ := by
  let := p.params
  let : ShakeTable := ⟨fun _ ↦ 0⟩
  refine (Qrom.Assembly.queriedInputs_congr _ fun x hx ↦ ?_).symm
  have hfit := Qrom.Assembly.fit_of_mem_trace _ pk m σ hx
  rw [StaticWave.Wots.keccakTable_withBases G R hfit.2]
  exact (symm_addrDigests G hfit.1).symm

end Digests

/-! ## The typed trace as byte calls -/

/-- **Every input of the typed trace is a byte call of the byte-call verifier**, answered by `G`. -/
theorem byteCalls_of_mem_trace (p : Profile) {G : Hash} (hG : ∀ x, (G x).length = 32)
    (R : Bases) (pk : @PublicKey p.params) (F : QuantumGame.F) (hF : F.2.length = SIG) {x : Bytes}
    (hx : x ∈ @Security.SignatureWitness.trace p.params
      (StaticWave.Wots.keccakTable (withBases G R)) pk (decMessage F.1)
      (decSignature p F.2)) :
    ByteCalls G (Gen.verify byteHashes (@encPublicKey p.params pk) F.1.toList F.2) x := by
  let := p.params
  let : ShakeTable := ⟨fun _ ↦ 0⟩
  have hfit := Qrom.Assembly.fit_of_mem_trace _ pk _ _ hx
  rw [trace_addrDigests p G R] at hx
  have he : ∃ e ∈ (logRun (addrDigests G) (Qrom.Assembly.verifyOC (encPublicKey pk) F)).2,
      e.1 = address x := by
    rw [Qrom.Assembly.verifyOC_log p (addrDigests G) pk F hF]
    exact ⟨_, List.mem_map_of_mem hx, rfl⟩
  obtain ⟨e, he, hex⟩ := he
  rw [verifyOC_eq_readRun] at he
  obtain ⟨z, hz, hze⟩ := log_readRun (addrDigests G) G _
    (fun z hz ↦ (cellBytes_addrDigests (hG z) (byteCalls_short hz)).symm) e he
  rwa [address_inj (byteCalls_short hz) hfit.1 (hze.trans hex)] at hz

/-- **At a permutation, every input of the typed trace is a byte call answered by the Keccak
program.** -/
theorem byteCalls_of_mem_trace_perm (p : Profile) (σ : Permutation) (R : Bases)
    (pk : @PublicKey p.params) (F : QuantumGame.F) (hF : F.2.length = SIG) {x : Bytes}
    (hx : x ∈ @Security.SignatureWitness.trace p.params
      (StaticWave.Wots.keccakTable (withBases (publicH σ) R)) pk (decMessage F.1)
      (decSignature p F.2)) :
    ByteCalls (fun x ↦ (keccakProg x).eval σ)
      (Gen.verify byteHashes (@encPublicKey p.params pk) F.1.toList F.2) x := by
  rw [show (fun x ↦ (keccakProg x).eval σ) = publicH σ from
    funext fun x ↦ lifts_keccakProg σ x]
  exact byteCalls_of_mem_trace p (publicH_length σ) R pk F hF hx

/-! ## Held Keccak-256 runs of the typed trace -/

theorem Fills.of_sub {V V' : DbReg X Z} {t : SpongeKeys X Z} (hV : Sub V V') (ht : Fills V' t) :
    Fills V t :=
  ⟨fun z a h ↦ ht.1 z a (hV.1 z a h), fun x a h ↦ ht.2.1 x a (hV.2.1 x a h),
    fun x a h ↦ ht.2.2 x a (hV.2.2 x a h)⟩

/-- **Every input of the typed trace has a held Keccak-256 run** along a held verifier run, the
trace taken at the actual permutation of every total `t` agreeing with the view. -/
theorem held_trace {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z} (ht : Fills V t)
    (p : Profile) (P : Word) (T : Table) (R : Bases) (pk : @PublicKey p.params) (f : QuantumGame.F)
    (hf : f.2.length = SIG) {a : Bool}
    (h : heldEval π V (verifyProg P T (@encPublicKey p.params pk) f) = some a) {x : Bytes}
    (hx : x ∈ @Security.SignatureWitness.trace p.params
      (StaticWave.Wots.keccakTable (withBases (publicH (toKeccak (spongePerm t π))) R))
      pk (decMessage f.1) (decSignature p f.2)) :
    ∃ b, heldEval π V (keccakProg x) = some b :=
  held_verify_calls ht P T _ f h x (byteCalls_of_mem_trace_perm p _ R pk f hf hx)

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)

/-- The typed key of the private party in the shadow world. -/
noncomputable abbrev shadowKey (F D : DbReg X Z) : @PublicKey p.params :=
  (leanSphincs.Quantum.Codec.keysOf p (StaticWave.Wots.keccakTable
    (withBases (publicH (shadowPerm π F D)) zeroBases))
    (@StaticWave.Wots.shakeTable p.params P T) zeros).1

/-- **Every input of the shadow world's typed trace of a held judge acceptance has a held
Keccak-256 run** on the physical view. -/
theorem held_trace_shadow {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    {W D : DbReg X Z} (hs : Sub W (shadowF π p P T y f))
    (hc : NoContact (shadowF π p P T y f) W D) {o : Output}
    (hacc : heldEval π (hwView W D) (verifyProg P T (judgeKey p P y) o.1) = some true) {x : Bytes}
    (hx : x ∈ @Security.SignatureWitness.trace p.params
      (StaticWave.Wots.keccakTable
        (withBases (publicH (shadowPerm π (shadowF π p P T y f) D)) zeroBases))
      (shadowKey π p P T (shadowF π p P T y f) D) (decMessage o.1.1) (decSignature p o.1.2)) :
    ∃ b, heldEval π (hwView W D) (keccakProg x) = some b := by
  have hpk : @encPublicKey p.params (shadowKey π p P T (shadowF π p P T y f) D) =
      judgeKey p P y :=
    (leanSphincs.Quantum.Codec.honest_pk (@StaticWave.Wots.hashesAgree p.params _
      (length_withBases (publicH_length _) zeroBases) P T) zeros).symm.trans
      (detached_pk_shadow π p P T y hf D)
  have hlen : o.1.2.length = SIG := by
    by_contra hne
    have h := verifyProg_shadow hs hc P T _ o.1 hacc
    unfold Gen.verify at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr hne)))] at h
    exact Bool.false_ne_true h
  rw [← hpk] at hacc
  exact held_trace ((fills_shadowKeys _ D).of_sub (sub_hwView hs hc)) p P T zeroBases _ o.1 hlen
    hacc hx

end leanSphincs.QuantumGame.Qrpm.Judge

end
