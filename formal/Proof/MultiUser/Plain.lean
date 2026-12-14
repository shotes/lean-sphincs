module

public import Proof.Transfer.CountingModes
public import Proof.Transfer.VerifierMode
public import Proof.Transfer.Users
public import Proof.Spec.Transport
public import Proof.MultiUser.Product

@[expose] public section

/-!
# The game of `n` users without counts

The statement's game (`Model/SufCma.lean`) counts the work of a run; the transfer to the
random-oracle model bounds the adversary's queries on every path instead. `plainUsersGame` is the
statement's game for `n` users without counts: it returns whether the forgery verifies under its
user's key, that user was asked for at most `limit` signatures, and the signer never returned the
forgery for that user (`usersWinning`). `usersWithWin` is `n` users of a scheme as a scheme with
this winning condition (`Proof/Transfer/WithWin.lean`), the seeds of all users drawn before key
generation.

Under a fixed permutation:
* a win of the statement's game counts at least the calls of an accepting verification
  (`le_verifier_of_users_win`);
* a win of the statement's game with at most `q₁` own calls of `π` and `π⁻¹`, at most `q₂` signing
  requests and at most `limit` requests for the forgery's user is a win of the game without counts
  of the adversary cut to `q₁` calls and `q₂` requests (`prEvent_forgeryGame_le_plain`);
* for two encodings of one scheme (`Model.Encoding`), a win of the game without counts of the new
  scheme is a win of the game of `usersWithWin` of the old scheme with the translated adversary
  (`Encoding.prEvent_users_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser

open Model Transfer Signing

/-! ## Families drawn in turn -/

/-- Drawing a family of maps is the map of drawing the family. -/
theorem mOfFn_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β) :
    ∀ (n : ℕ) (g : Fin n → m α),
      Fin.mOfFn n (fun j ↦ f <$> g j) = (fun xs j ↦ f (xs j)) <$> Fin.mOfFn n g
  | 0, _ => by simp only [Fin.mOfFn_zero, map_pure]; congr 1; funext j; exact j.elim0
  | n + 1, g => by
    rw [Fin.mOfFn_succ, Fin.mOfFn_succ, mOfFn_map f n]
    simp only [map_bind, bind_map_left, map_pure]
    refine bind_congr fun a ↦ bind_congr fun rest ↦ congrArg pure (funext fun j ↦ ?_)
    induction j using Fin.cases <;> rfl

/-- Families of draws equal in distribution, entry by entry, are equal in distribution. -/
theorem mOfFn_evalDistEq {α : Type} :
    ∀ (n : ℕ) {g g' : Fin n → ProbComp α}, (∀ j, g j =ᵈ g' j) → Fin.mOfFn n g =ᵈ Fin.mOfFn n g'
  | 0, _, _, _ => EvalDistEq.rfl
  | n + 1, _, _, h => by
    rw [Fin.mOfFn_succ, Fin.mOfFn_succ]
    exact (h 0).bind fun _ ↦ (mOfFn_evalDistEq n fun j ↦ h j.succ).bind fun _ ↦ EvalDistEq.rfl

/-- `n` computations of cost at most `K` each, in turn, cost at most `n · K`. -/
theorem queryCostAtMost_mOfFn {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (w : ι → ℕ)
    (K : ℕ) : ∀ (n : ℕ) (g : Fin n → OracleComp spec α), (∀ j, QueryCostAtMost (g j) w K) →
      QueryCostAtMost (Fin.mOfFn n g) w (n * K)
  | 0, _, _ => isWeightBound_pure _ _ _
  | n + 1, g, h => by
    rw [Fin.mOfFn_succ]
    exact ((h 0).bind fun _ ↦ (queryCostAtMost_mOfFn w K n _ fun j ↦ h j.succ).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by rw [Nat.succ_mul]; omega)

/-! ## The part of a transcript about one user -/

variable {Seed PK SK M Sig Seed' PK' SK' M' Sig' : Type}

/-- The part of a transcript about user `u` has an entry for each request for `u`. -/
theorem userLog_length {n : ℕ} {Req Resp : Type} (L : QueryLog ((Fin n × Req) →ₒ Resp))
    (u : Fin n) : (userLog L u).length = L.countP fun entry ↦ entry.1.1 = u := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u
    · simp [userLog, hx] at ih ⊢
      exact ih
    · simp [userLog, hx] at ih ⊢
      exact ih

/-- A forgery is in the part of the transcript about its user exactly when the transcript has it
for that user. -/
theorem exists_userLog_iff {n : ℕ} (L : QueryLog (SigningOracle n M Sig)) (u : Fin n) (m : M)
    (signature : Sig) :
    (∃ entry ∈ userLog L u, entry.1 = m ∧ entry.2 = some signature) ↔
      ∃ entry ∈ L, entry.1 = (u, m) ∧ entry.2 = some signature := by
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e', he', hee'⟩ := List.mem_filterMap.mp he
    split_ifs at hee' with hu
    cases hee'
    exact ⟨e', he', Prod.ext hu h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    refine ⟨⟨e.1.2, e.2⟩, List.mem_filterMap.mpr ⟨e, he, ?_⟩, congrArg Prod.snd h1, h2⟩
    simp [congrArg Prod.fst h1]

/-- The entries of a list of pairs that are about user `u`, without the user. -/
def userEntries {n : ℕ} {Req Resp : Type} (L : List ((Fin n × Req) × Resp)) (u : Fin n) :
    List (Req × Resp) :=
  L.filterMap fun x ↦ if x.1.1 = u then some (x.1.2, x.2) else none

/-- The part about user `u` of a transcript whose answers are mapped. -/
theorem userLog_map_response {n : ℕ} {Req Resp Resp' : Type} (g : Resp → Resp')
    (L : List ((Fin n × Req) × Resp)) (u : Fin n) :
    userLog (L.map fun x ↦ (⟨x.1, g x.2⟩ : (_ : Fin n × Req) × Resp')) u =
      (userEntries L u).map fun x ↦ (⟨x.1, g x.2⟩ : (_ : Req) × Resp') := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u <;> simp_all [userLog, userEntries]

/-- The part about user `u` of a transcript whose requests are mapped, their users kept. -/
theorem userLog_map_request {n : ℕ} {Req Req' Resp : Type} (h : Req' → Req)
    (L : List ((Fin n × Req') × Resp)) (u : Fin n) :
    userLog (L.map fun x ↦ (⟨(x.1.1, h x.1.2), x.2⟩ : (_ : Fin n × Req) × Resp)) u =
      (userEntries L u).map fun x ↦ (⟨h x.1, x.2⟩ : (_ : Req) × Resp) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u <;> simp_all [userLog, userEntries]

/-! ## The games -/

section Games

variable [DecidableEq M] [DecidableEq Sig]

/-- The winning condition of `n` users: at most `limit` requests for the forgery's user, and a
forgery that the signer never returned for that user. -/
def usersWinning (limit : ℕ) {n : ℕ} (log : QueryLog (SigningOracle n M Sig))
    (forgery : Fin n × M × Sig) : Bool :=
  decide ((userLog log forgery.1).length ≤ limit ∧
    ¬∃ entry ∈ userLog log forgery.1, entry.1 = forgery.2.1 ∧ entry.2 = some forgery.2.2)

/-- `n` users of a scheme as one scheme of the statement: independent seeds, drawn first, a key pair
per user, and messages that name a user, signed and verified with that user's keys. -/
def usersScheme (scheme : SignatureScheme Seed PK SK M Sig) (n : ℕ) :
    SignatureScheme (Fin n → Seed) (Fin n → PK) (Fin n → SK) (Fin n × M) Sig where
  sampleSeed := Fin.mOfFn n fun _ ↦ scheme.sampleSeed
  generateKeys seeds := splitKeys <$> Fin.mOfFn n fun u ↦ scheme.generateKeys (seeds u)
  sign secretKeys request := scheme.sign (secretKeys request.1) request.2
  verify publicKeys request signature := scheme.verify (publicKeys request.1) request.2 signature

/-- `n` users of a scheme as a scheme with a winning condition: independent seeds, drawn first, a
key pair per user, requests and forgeries that name a user, and the winning condition
`usersWinning`. -/
def usersWithWin (scheme : SignatureScheme Seed PK SK M Sig) (n limit : ℕ) :
    SchemeWithWin (Fin n → Seed) (Fin n → PK) (Fin n → SK) (Fin n × M) (Option Sig)
      (Fin n × M × Sig) where
  sampleSeed := Fin.mOfFn n fun _ ↦ scheme.sampleSeed
  generateKeys seeds := splitKeys <$> Fin.mOfFn n fun u ↦ scheme.generateKeys (seeds u)
  sign secretKeys request := scheme.sign (secretKeys request.1) request.2
  verify publicKeys forgery := scheme.verify (publicKeys forgery.1) forgery.2.1 forgery.2.2
  winningCondition := usersWinning limit

/-- The game without counts after the adversary's phase: the verification of the forgery under its
user's public key, and the winning condition. -/
def plainUsersTail (scheme : SignatureScheme Seed PK SK M Sig) (limit : ℕ) {n : ℕ}
    (keys : Fin n → PK × SK) (z : (Fin n × M × Sig) × QueryLog (SigningOracle n M Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.verify (keys z.1.1).1 z.1.2.1 z.1.2.2 >>= fun verified ↦
    pure (usersWinning limit z.2 z.1 && verified)

/-- The game without counts for `n` users: for each user in turn a seed and key generation, then the
adversary, which queries coins, `π`, `π⁻¹` and the signing oracle (each request and answer logged),
then `plainUsersTail`. -/
noncomputable def plainUsersGame (scheme : SignatureScheme Seed PK SK M Sig) (n limit : ℕ)
    (adversary : Adversary n PK M Sig) : OracleComp RandomPermutationOracles Bool :=
  Fin.mOfFn n (fun _ ↦ liftM scheme.sampleSeed >>= scheme.generateKeys) >>= fun keys ↦
    phase (fun request ↦ scheme.sign (keys request.1).2 request.2)
      (adversary fun u ↦ (keys u).1) >>= plainUsersTail scheme limit keys

/-- The game without counts, with the keys of the statement's game (`userKeys`), their counts
dropped. -/
theorem plainUsersGame_eq (scheme : SignatureScheme Seed PK SK M Sig) (n limit : ℕ)
    (adversary : Adversary n PK M Sig) :
    plainUsersGame scheme n limit adversary =
      Fin.mOfFn n (fun _ ↦ userKeys scheme) >>= fun keys ↦
        phase (fun request ↦ scheme.sign (keys request.1).1.2 request.2)
          (adversary fun u ↦ (keys u).1.1) >>= plainUsersTail scheme limit fun u ↦ (keys u).1 := by
  have h : (fun _ : Fin n ↦ liftM scheme.sampleSeed >>= scheme.generateKeys) =
      fun _ ↦ Prod.fst <$> userKeys scheme := by
    funext _
    simp only [userKeys, map_bind, fst_map_withQueryCost]
  rw [plainUsersGame, h, mOfFn_map, bind_map_left]

omit [DecidableEq M] [DecidableEq Sig] in
/-- The statement's oracles for `n` users are the one-key oracles of `usersScheme`. -/
theorem countedOracles_eq_usersScheme (scheme : SignatureScheme Seed PK SK M Sig) {n : ℕ}
    (secretKeys : Fin n → SK) :
    countedOracles scheme secretKeys =
      SingleUser.countedOracles (usersScheme scheme n) secretKeys := by
  funext t
  rcases t with t | ⟨u, m⟩ <;> rfl

/-- An event of a pure computation that implies an event of another has at most its probability. -/
theorem prEvent_pure_le {α β : Type} {a : α} {b : β} {P : α → Prop} {Q : β → Prop}
    (h : P a → Q b) :
    Pr{let y ← (pure a : ProbComp α)}[P y] ≤ Pr{let y ← (pure b : ProbComp β)}[Q y] := by
  classical
  by_cases hP : P a
  · simp [hP, h hP]
  · simp [hP]

/-- Under a fixed permutation: a win of the statement's game with at most `q₁` own calls of `π`
and `π⁻¹`, at most `q₂` signing requests (for all users) and at most `limit` requests for the user
of the forgery, against a win of the game without counts of the adversary cut to `q₁` calls and `q₂`
requests. -/
theorem prEvent_forgeryGame_le_plain (scheme : SignatureScheme Seed PK SK M Sig) {n : ℕ}
    (adversary : Adversary n PK M Sig) (q₁ q₂ limit : ℕ) (σ : Equiv.Perm KeccakState) :
    Pr{let r ← simulateQ (permutationImpl σ) (forgeryGame scheme adversary)}[
        r.won = true ∧ r.counts .direct ≤ q₁ ∧ r.counts .sign ≤ q₂ ∧
          r.counts .signTarget ≤ limit] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (plainUsersGame scheme n limit fun pks ↦ truncate (adversary pks) q₁ q₂)}[b = true] := by
  rw [forgeryGame_eq_users, simulateQ_map, prEvent_map, usersGame, plainUsersGame_eq, simulateQ_bind,
    simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  rw [countedOracles_eq_usersScheme]
  have key := prEvent_countedRun_le_truncate (usersScheme scheme n) (fun u ↦ (keys u).1.2) σ q₁ q₂
    (usersTail scheme keys) (plainUsersTail scheme limit fun u ↦ (keys u).1)
    (fun r ↦ r.1.won = true ∧ r.1.counts .direct ≤ q₁ ∧ r.1.counts .sign ≤ q₂ ∧
      r.1.counts .signTarget ≤ limit) (fun b ↦ b = true) ?_ ?_
    (adversary fun u ↦ (keys u).1.1) [] 0
  · simp only [Pi.zero_apply, Nat.sub_zero, List.nil_append] at key
    exact key
  · intro x L C hC
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [usersTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro h
    exact hC (by simpa only [counts_end_direct, counts_end_sign] using ⟨h.2.1, h.2.2.1⟩)
  · intro x L C _ _
    refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun v k ↦ ?_
    simp only [simulateQ_pure]
    refine prEvent_pure_le fun h ↦ ?_
    obtain ⟨hw, -, -, hN⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    refine ⟨?_, hw.1⟩
    simp only [usersWinning, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [userLog_length]
      simp only [QueryCounts.single, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, add_zero] at hN
      exact (Nat.le_add_left _ _).trans hN
    · rw [exists_userLog_iff]
      exact hw.2

/-- Under a fixed permutation, when an accepting verification makes at least `V` calls of `π`
(`AcceptCost`), a run of the statement's game that the adversary wins counts at least `V` calls of
the verifier. -/
theorem le_verifier_of_users_win {scheme : SignatureScheme Seed PK SK M Sig} {V : ℕ}
    (hV : AcceptCost scheme V) (σ : Equiv.Perm KeccakState) {n : ℕ}
    (adversary : Adversary n PK M Sig) (r : GameResult)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (forgeryGame scheme adversary)))
    (hw : r.won = true) : V ≤ r.counts .verifier := by
  rw [forgeryGame_eq_users, simulateQ_map, support_map] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  simp only [usersGame, usersTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨keys, -, z, -, v, hv, rfl⟩ := hr
  have hacc : v.1 = true := (Bool.and_eq_true_iff.mp hw).1
  have := hV σ _ _ _ v hv hacc
  simp only [QueryCounts.single, Pi.add_apply, Pi.single_eq_same]
  omega

end Games

/-! ## Two encodings of one scheme, for `n` users -/

section Encoding

variable {old : SignatureScheme Seed PK SK M Sig} {new : SignatureScheme Seed' PK' SK' M' Sig'}

/-- The adversary against `n` users of `old` that runs an adversary against `n` users of `new`:
public keys encoded, signing requests decoded and their answers encoded, the forgery decoded. -/
def _root_.leanSphincs.Model.Encoding.usersAdversary (e : Model.Encoding old new) {n : ℕ}
    (adversary : Adversary n PK' M' Sig')
    (publicKeys : Fin n → PK) :
    OracleComp (RandomPermutationOracles + SigningOracle n M Sig) (Fin n × M × Sig) :=
  (fun f ↦ (f.1, e.forgery f.2)) <$>
    simulateQ (translate (fun request ↦ (request.1, e.request request.2)) e.response)
      (adversary fun u ↦ e.publicKey (publicKeys u))

variable [DecidableEq M] [DecidableEq Sig] [DecidableEq M'] [DecidableEq Sig']

/-- Under a fixed permutation: when a forgery that wins in `new` decodes to one that wins in `old`
(the condition of `Encoding.stronglyUnforgeable`), a win of the game without counts of `new` is a
win of the game of `usersWithWin old` with the translated adversary. -/
theorem _root_.leanSphincs.Model.Encoding.prEvent_users_le (e : Model.Encoding old new)
    (hwin : ∀ σ pk (f : M' × Sig') (L : List (M' × Option Sig)),
      e.verifyNew σ (e.publicKey pk) f.1 f.2 = true →
      (¬∃ entry ∈ L.map fun x ↦ (⟨x.1, e.response x.2⟩ : (_ : M') × Option Sig'),
        entry.1 = f.1 ∧ entry.2 = some f.2) →
      e.verifyOld σ pk (e.forgery f).1 (e.forgery f).2 = true ∧
        ¬∃ entry ∈ L.map fun x ↦ (⟨e.request x.1, x.2⟩ : (_ : M) × Option Sig),
          entry.1 = (e.forgery f).1 ∧ entry.2 = some (e.forgery f).2)
    (σ : Equiv.Perm KeccakState) {n : ℕ} (limit : ℕ) (adversary : Adversary n PK' M' Sig') :
    Pr{let b ← simulateQ (permutationImpl σ) (plainUsersGame new n limit adversary)}[b = true] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (forgeryGameWithWin (usersWithWin old n limit) (e.usersAdversary adversary))}[
        b = true] := by
  let N : (Fin n → Seed') → ProbComp Bool := fun ss ↦
    (fun z : (Fin n × M' × Sig') × QueryLog (SigningOracle n M' Sig') ↦
      usersWinning limit z.2 z.1 && e.verifyNew σ (e.keysNew σ (ss z.1.1)).1 z.1.2.1 z.1.2.2) <$>
      simulateQ (permutationImpl σ)
        (phase (fun request ↦ new.sign (e.keysNew σ (ss request.1)).2 request.2)
          (adversary fun u ↦ (e.keysNew σ (ss u)).1))
  let O : (Fin n → Seed) → ProbComp Bool := fun ss ↦
    (fun z : (Fin n × M × Sig) × QueryLog (SigningOracle n M Sig) ↦
      usersWinning limit z.2 z.1 && e.verifyOld σ (e.keysOld σ (ss z.1.1)).1 z.1.2.1 z.1.2.2) <$>
      simulateQ (permutationImpl σ)
        (phase (fun request ↦ old.sign (e.keysOld σ (ss request.1)).2 request.2)
          (e.usersAdversary adversary fun u ↦ (e.keysOld σ (ss u)).1))
  have hN : simulateQ (permutationImpl σ) (plainUsersGame new n limit adversary) =
      Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= N := by
    have hk : (Fin.mOfFn n fun _ ↦ simulateQ (permutationImpl σ)
        (liftM new.sampleSeed >>= new.generateKeys)) =
        (fun ss u ↦ e.keysNew σ (ss u)) <$> Fin.mOfFn n fun _ ↦ new.sampleSeed := by
      rw [← mOfFn_map]
      congr 1
      funext _
      rw [simulateQ_bind, simulateQ_permutationImpl_liftM]
      simp only [e.keysNew_eq, bind_pure_comp]
    rw [plainUsersGame, simulateQ_bind, simulateQ_mOfFn, hk, bind_map_left]
    refine bind_congr fun ss ↦ ?_
    simp only [N, plainUsersTail, simulateQ_bind, simulateQ_map, e.verifyNew_eq, map_pure,
      bind_pure_comp]
  have hO : simulateQ (permutationImpl σ)
      (forgeryGameWithWin (usersWithWin old n limit) (e.usersAdversary adversary)) =
      Fin.mOfFn n (fun _ ↦ old.sampleSeed) >>= O := by
    simp only [forgeryGameWithWin, usersWithWin, simulateQ_bind, simulateQ_map,
      simulateQ_permutationImpl_liftM, simulateQ_mOfFn, e.keysOld_eq, Fin.mOfFn_pure, map_pure,
      pure_bind, e.verifyOld_eq, splitKeys, bind_pure_comp, O]
  rw [hN, hO]
  have hstep : ∀ ss, Pr{let b ← N ss}[b = true] ≤
      Pr{let b ← O fun u ↦ e.seed (ss u)}[b = true] := by
    intro ss
    simp only [N, O]
    rw [Model.Encoding.usersAdversary, phase_map, simulateQ_map, prEvent_map, prEvent_map,
      prEvent_map]
    simp only [e.publicKey_eq]
    have key := prEvent_phase_translate_le σ
      (fun request : Fin n × M' ↦ (request.1, e.request request.2)) e.response
      (fun request : Fin n × M ↦ old.sign (e.keysOld σ (e.seed (ss request.1))).2 request.2)
      (fun request : Fin n × M' ↦ new.sign (e.keysNew σ (ss request.1)).2 request.2)
      (fun request : Fin n × M ↦ e.signOld σ (e.keysOld σ (e.seed (ss request.1))).2 request.2)
      (fun request ↦ e.signOld_eq σ _ _) (fun request ↦ ?_)
      (adversary fun u ↦ e.publicKey (e.keysOld σ (e.seed (ss u))).1)
      (fun a w ↦ (usersWinning limit w a &&
        e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed (ss a.1))).1) a.2.1 a.2.2) = true)
      (fun a w ↦ (usersWinning limit w (a.1, e.forgery a.2) &&
        e.verifyOld σ (e.keysOld σ (e.seed (ss a.1))).1 (e.forgery a.2).1
          (e.forgery a.2).2) = true) ?_
    · exact key
    · rw [e.signNew_eq, e.sign_eq]
    · intro a L hP
      simp only [Bool.and_eq_true, usersWinning, decide_eq_true_eq] at hP ⊢
      rw [userLog_map_response] at hP
      rw [userLog_map_request]
      obtain ⟨⟨hlen, hfresh⟩, hv⟩ := hP
      obtain ⟨hv', hfresh'⟩ := hwin σ _ a.2 (userEntries L a.1) hv hfresh
      refine ⟨⟨?_, hfresh'⟩, hv'⟩
      simpa only [List.length_map] using hlen
  calc Pr{let b ← Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= N}[b = true]
      ≤ Pr{let b ← Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= fun ss ↦
          O fun u ↦ e.seed (ss u)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← Fin.mOfFn n (fun _ ↦ old.sampleSeed) >>= O}[b = true] := by
        have hd : ((fun ss u ↦ e.seed (ss u)) <$> Fin.mOfFn n fun _ ↦ new.sampleSeed) =ᵈ
            Fin.mOfFn n fun _ ↦ old.sampleSeed := by
          rw [← mOfFn_map]
          exact mOfFn_evalDistEq n fun _ ↦ e.seed_uniform
        rw [← (hd.bind_left O).prEvent_eq, bind_map_left]

end Encoding

end leanSphincs.MultiUser

end
