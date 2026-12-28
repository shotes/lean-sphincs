import leanSphincs
import Statements.QuantumSecurity

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of one of the two keys is not the
one written here. `#check` and `#print` do not show instance arguments (the key): the `example`s write it.
-/

/-! ## The headline theorems -/

/--
info: leanSphincs.unforgeabilityStandardUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 1 130687
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityStandardUsers

/--
info: leanSphincs.unforgeabilityAutomatedUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 1 33981680
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityAutomatedUsers

/--
info: leanSphincs.multiUserUnforgeabilityStandardSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 10) 130687
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 154 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 20) 130687
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 148 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 30) 130687
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier}
        144 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) (2 ^ 40) 130687
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 140
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityStandardSignMode

/--
info: leanSphincs.multiUserUnforgeabilityAutomatedSignMode : leanSphincs.Model.StronglyUnforgeable
    (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 10) 33981680
    {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 155 ∧
  leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 20) 33981680
      {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 151 ∧
    leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 30) 33981680
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier}
        147 ∧
      leanSphincs.Model.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) (2 ^ 40) 33981680
        {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signingRequests, leanSphincs.Model.QueryKind.verifier} 144
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/--
info: leanSphincs.fixedCostsStandardUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 628748 920
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsStandardUsers

/--
info: leanSphincs.fixedCostsAutomatedUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 643825664 920
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsAutomatedUsers

/--
info: leanSphincs.signingCostStandardUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 130687 355857 fun q => (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostStandardUsers

/--
info: leanSphincs.signingCostAutomatedUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 33981680 365904 fun q => (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostAutomatedUsers

/--
info: leanSphincs.correctness : ∀ (profile : leanSphincs.Spec.Profile),
  leanSphincs.Model.Correct (leanSphincs.Spec.scheme profile) fun q => ↑q ^ 2 / 2 ^ 436
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.correctness

/--
info: @leanSphincs.randomPermutationModelEquiv : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α),
  leanSphincs.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanSphincs.Model.uniformPermutation
    simulateQ (leanSphincs.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv

/--
info: @leanSphincs.randomPermutationModelEquiv_prEvent : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α) (p : α → Prop),
  Pr{let x ← leanSphincs.Model.runWithRandomPermutation game}[p x] =
    Pr{let x ←
          do
            let σ ← leanSphincs.Model.uniformPermutation
            simulateQ (leanSphincs.Model.permutationImpl σ) game}[p x]
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv_prEvent

/--
info: leanSphincs.seedRecoveryStandardUsers : leanSphincs.Model.SeedRecoveryResistant
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signer, leanSphincs.Model.QueryKind.verifier} 236
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.seedRecoveryStandardUsers

/--
info: leanSphincs.seedRecoveryAutomatedUsers : leanSphincs.Model.SeedRecoveryResistant
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.signer, leanSphincs.Model.QueryKind.verifier} 236
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.seedRecoveryAutomatedUsers

/-! The scheme of the security and correctness theorems is the one of `Scheme/Spec.lean`. -/

example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).generateKeys = fun seed ↦ leanSphincs.Spec.keygen seed.toList p.b := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).sign = fun sk m ↦ leanSphincs.Spec.sign sk m.toList := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).verify = fun pk m signature ↦ leanSphincs.Spec.verify pk m.toList signature := rfl
example : leanSphincs.Spec.Profile.standard.b = 10 ∧ leanSphincs.Spec.Profile.automated.b = 20 := ⟨rfl, rfl⟩

/-- Signing: for a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and at most
the signature limit of signing requests, the signer returns a signature within that many permutation
calls, except with probability `(q + 1) · 2^-160`. -/
example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
    (maxSignings := 130687) (calls := 355857) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 160) :=
  leanSphincs.signingCostStandardUsers

example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
    (maxSignings := 33981680) (calls := 365904) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 160) :=
  leanSphincs.signingCostAutomatedUsers

/-! ## Quantum security -/

/--
info: leanSphincs.qrpmUnforgeabilityStandard : ∀ (q depth : ℕ),
  leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 1 depth
      130687 130687 {leanSphincs.Model.Quantum.QueryKind.direct} q
      (↑(5400 * q * depth + 3456 * q * 2 ^ 20) / 2 ^ 160 + 3 / 2 ^ 78) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 108 →
        leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 1
          depth 130687 130687 {leanSphincs.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityStandard

/--
info: leanSphincs.qrpmUnforgeabilityAutomated : ∀ (q depth : ℕ),
  leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 1 depth
      33981680 33981680 {leanSphincs.Model.Quantum.QueryKind.direct} q
      (↑(7776 * q * depth + 3456 * q) / 2 ^ 160 + 3 / 2 ^ 68) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 107 →
        leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 1
          depth 33981680 33981680 {leanSphincs.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.qrpmUnforgeabilityAutomated

/--
info: leanSphincs.multiUserQrpmUnforgeabilityStandard : ∀ (q depth : ℕ),
  have maxUsers := 2 ^ 40;
  have maxSignings := 130687;
  leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) maxUsers
      depth maxSignings (maxUsers * maxSignings) {leanSphincs.Model.Quantum.QueryKind.direct} q
      (↑(683341369 * q * depth + 138246 * q * 2 ^ 20) / 2 ^ 160 + 1 / 2 ^ 32) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 91 →
        leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
          maxUsers depth maxSignings (maxUsers * maxSignings) {leanSphincs.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserQrpmUnforgeabilityStandard

/--
info: leanSphincs.multiUserQrpmUnforgeabilityAutomated : ∀ (q depth : ℕ),
  have maxUsers := 2 ^ 40;
  have maxSignings := 33981680;
  leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) maxUsers
      depth maxSignings (maxUsers * maxSignings) {leanSphincs.Model.Quantum.QueryKind.direct} q
      (↑(61542052 * q * depth + 138246 * q) / 2 ^ 160 + 1 / 2 ^ 36) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 94 →
        leanSphincs.Model.Quantum.StronglyUnforgeable (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
          maxUsers depth maxSignings (maxUsers * maxSignings) {leanSphincs.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.multiUserQrpmUnforgeabilityAutomated

/-! ## The scheme over the permutation

`Proof/Generic/OverPermutation.lean`: each Keccak-256 call is Keccak-256 over `π` and each SHAKE256 call is SHAKE256
over `π` read to the length of the call (52, 800, 20,480 or 200 bytes for the standard users' key). -/

/--
info: def leanSphincs.Rpm.rpmScheme : [inst : leanSphincs.Params] →
  leanSphincs.Model.SignatureScheme leanSphincs.MasterSeed leanSphincs.PublicKey leanSphincs.Seeded.SecretKey
    leanSphincs.Message leanSphincs.Signature :=
fun [leanSphincs.Params] =>
  { sampleSeed := leanSphincs.sampleMasterSeed, generateKeys := fun seed => leanSphincs.Seeded.keygenFromSeed seed,
    sign := fun secretKey message => leanSphincs.Seeded.sign secretKey message,
    verify := fun publicKey message signature => leanSphincs.Concrete.verify publicKey message signature }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Rpm.rpmScheme

/-- The same with the hashes written: the algorithms run over the model's oracles, Keccak-256 and SHAKE256 being
the sponges over `π`. -/
example (P : leanSphincs.Params) :
    @leanSphincs.Rpm.rpmScheme P =
      { sampleSeed := leanSphincs.sampleMasterSeed
        generateKeys := fun seed ↦ @leanSphincs.Seeded.keygenFromSeed P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) seed
        sign := fun secretKey message ↦ @leanSphincs.Seeded.sign P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) secretKey message
        verify := fun publicKey message signature ↦ @leanSphincs.Concrete.verify P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation publicKey message signature } :=
  rfl

/--
info: inductive leanSphincs.ShakeRead : Type
number of parameters: 0
constructors:
leanSphincs.ShakeRead.keys : leanSphincs.ShakeRead
leanSphincs.ShakeRead.chains : leanSphincs.ShakeRead
leanSphincs.ShakeRead.leaves : leanSphincs.ShakeRead
leanSphincs.ShakeRead.surrogates : leanSphincs.ShakeRead
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead

/--
info: def leanSphincs.ShakeRead.bytes : [leanSphincs.Params] → leanSphincs.ShakeRead → ℕ :=
fun [leanSphincs.Params] x =>
  match x with
  | leanSphincs.ShakeRead.keys => leanSphincs.hashBytes + 32
  | leanSphincs.ShakeRead.chains => leanSphincs.hashBytes * leanSphincs.numChains
  | leanSphincs.ShakeRead.leaves => leanSphincs.hashBytes * 2 ^ leanSphincs.forsHeight
  | leanSphincs.ShakeRead.surrogates => leanSphincs.hashBytes * (leanSphincs.totalHeight - leanSphincs.subtreeHeight)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead.bytes

example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .keys = 52 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .chains = 800 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .leaves = 20480 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .surrogates = 200 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .keys = 52 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .chains = 800 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .leaves = 20480 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .surrogates = 0 := rfl

/-! ## The model

Every definition of `Model/`, first the random permutation model (`Model/RandomPermutationModel.lean`). -/

/--
info: @[reducible] def leanSphincs.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.KeccakState

/--
info: inductive leanSphincs.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanSphincs.Model.PermutationQuery.forward : {S : Type} → S → leanSphincs.Model.PermutationQuery S
leanSphincs.Model.PermutationQuery.inverse : {S : Type} → S → leanSphincs.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationQuery

/--
info: @[reducible] def leanSphincs.Model.permutationOracleSpec : (S : Type) →
  OracleSpec (leanSphincs.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationOracleSpec

/--
info: @[reducible] def leanSphincs.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationEdges

/--
info: @leanSphincs.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanSphincs.Model.forwardLookup ([] : leanSphincs.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (x : S) :
    leanSphincs.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanSphincs.Model.forwardLookup E x := rfl

/--
info: @leanSphincs.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanSphincs.Model.inverseLookup ([] : leanSphincs.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (y : S) :
    leanSphincs.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanSphincs.Model.inverseLookup E y := rfl

/--
info: def leanSphincs.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformAvoiding

/--
info: def leanSphincs.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanSphincs.Model.permutationOracleSpec S)
          (StateT (leanSphincs.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanSphincs.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanSphincs.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.snd E)
  | leanSphincs.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanSphincs.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutation

/--
info: @[reducible] def leanSphincs.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState) :=
unifSpec + leanSphincs.Model.permutationOracleSpec leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.RandomPermutationOracles

/--
info: def leanSphincs.Model.permutationCallCost : leanSphincs.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationCallCost

/--
info: def leanSphincs.Model.queryPermutation : leanSphincs.Model.KeccakState →
  OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanSphincs.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.queryPermutation

/--
info: def leanSphincs.Model.lazyRandomPermutationOracles : QueryImpl leanSphincs.Model.RandomPermutationOracles
  (StateT (leanSphincs.Model.PermutationEdges leanSphincs.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanSphincs.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutationOracles

/--
info: def leanSphincs.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanSphincs.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanSphincs.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.runWithRandomPermutation

/--
info: def leanSphincs.Model.permutationImpl : Equiv.Perm leanSphincs.Model.KeccakState →
  QueryImpl leanSphincs.Model.RandomPermutationOracles ProbComp :=
fun σ x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr (leanSphincs.Model.PermutationQuery.forward x) => pure (σ x)
  | Sum.inr (leanSphincs.Model.PermutationQuery.inverse y) => pure ((Equiv.symm σ) y)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationImpl

/--
info: def leanSphincs.Model.uniformPermutation : ProbComp (Equiv.Perm leanSphincs.Model.KeccakState) :=
$ᵗ Equiv.Perm leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformPermutation

/-! A signature scheme over the model's oracles (`Model/SignatureScheme.lean`). -/

/--
info: structure leanSphincs.Model.SignatureScheme (Seed PublicKey SecretKey Message Signature : Type) : Type
number of parameters: 5
fields:
  leanSphincs.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanSphincs.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanSphincs.Model.SignatureScheme.sign : SecretKey →
      Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature)
  leanSphincs.Model.SignatureScheme.verify : PublicKey →
      Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool
constructor:
  leanSphincs.Model.SignatureScheme.mk {Seed PublicKey SecretKey Message Signature : Type} (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool) :
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignatureScheme

/-! Correctness (`Model/Correctness.lean`). -/

/--
info: def leanSphincs.Model.correctnessGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let __x ← leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost adversary
  match __x with
    | ((seed, message), calls) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey message
          match response with
            | some signature => do
              let __do_lift ← scheme.verify publicKey message signature
              pure (__do_lift, calls)
            | none => pure (false, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.correctnessGame

/--
info: def leanSphincs.Model.Correct : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme failure =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message)),
        Pr{let z ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.correctnessGame scheme adversary)}[match z with
            | (accepted, adversaryCalls) => accepted = false ∧ adversaryCalls ≤ q] ≤
          failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Correct

/-! Strong unforgeability with up to `maxUsers` users (`Model/SufCma.lean`). -/

/--
info: inductive leanSphincs.Model.QueryKind : Type
number of parameters: 0
constructors:
leanSphincs.Model.QueryKind.signingRequests : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.targetSigningRequests : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.direct : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.keygen : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.signer : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.verifier : leanSphincs.Model.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryKind

/--
info: @[reducible] def leanSphincs.Model.QueryCounts : Type :=
leanSphincs.Model.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts

/--
info: def leanSphincs.Model.QueryCounts.single : leanSphincs.Model.QueryKind → ℕ → leanSphincs.Model.QueryCounts :=
fun kind n => Pi.single kind n
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts.single

/--
info: def leanSphincs.Model.QueryCounts.work : leanSphincs.Model.QueryCounts → Finset leanSphincs.Model.QueryKind → ℕ :=
fun counts countingMode => ∑ kind ∈ countingMode, counts kind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts.work

/--
info: @[reducible] def leanSphincs.Model.SigningOracle : (numUsers : ℕ) →
  (Message : Type) → Type → OracleSpec (Fin numUsers × Message) :=
fun numUsers Message Signature => OracleSpec.ofFn fun x => Option Signature
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SigningOracle

/--
info: @[reducible] def leanSphincs.Model.Adversary : ℕ → Type → Type → Type → Type :=
fun numUsers PublicKey Message Signature =>
  (Fin numUsers → PublicKey) →
    OracleComp (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Adversary

/--
info: structure leanSphincs.Model.GameResult : Type
number of parameters: 0
fields:
  leanSphincs.Model.GameResult.won : Bool
  leanSphincs.Model.GameResult.counts : leanSphincs.Model.QueryCounts
constructor:
  leanSphincs.Model.GameResult.mk (won : Bool) (counts : leanSphincs.Model.QueryCounts) : leanSphincs.Model.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.GameResult

/--
info: def leanSphincs.Model.countedOracles : {Seed PublicKey SecretKey Message Signature : Type} →
  {numUsers : ℕ} →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      (Fin numUsers → SecretKey) →
        QueryImpl
          (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle numUsers Message Signature)
          (StateT
            ((leanSphincs.Model.SigningOracle numUsers Message Signature).QueryLog × leanSphincs.Model.QueryCounts)
            (OracleComp leanSphincs.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Message Signature} {numUsers} scheme secretKeys x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.direct
              (leanSphincs.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr (user, message) => do
    let __x ←
      liftM
          (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
            (scheme.sign (secretKeys user) message))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨(user, message), answer⟩],
              state.2 + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.signingRequests 1 +
                leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.countedOracles

/--
info: def leanSphincs.Model.forgeryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          leanSphincs.Model.Adversary numUsers PublicKey Message Signature →
            OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.GameResult :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme
    adversary =>
  do
  let keys ←
    Fin.mOfFn numUsers fun x => do
        let seed ← liftM scheme.sampleSeed
        leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed)
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1.1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).1.2
  let __x ← (simulateQ (leanSphincs.Model.countedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  match __x with
    | ((user, message, signature), log, counts) => do
      let __x ←
        leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
            (scheme.verify (publicKeys user) message signature)
      match __x with
        | (verified, verifierCalls) =>
          pure
            { won := verified && decide ¬∃ entry ∈ log, entry.fst = (user, message) ∧ entry.snd = some signature,
              counts :=
                counts +
                      leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.keygen (∑ user, (keys user).2) +
                    leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.targetSigningRequests
                      (List.countP (fun entry => decide (entry.fst.1 = user)) log) +
                  leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.verifier verifierCalls }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.forgeryGame

/--
info: def leanSphincs.Model.advantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          ℕ →
            Finset leanSphincs.Model.QueryKind →
              ℕ → leanSphincs.Model.Adversary numUsers PublicKey Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme
    maxSignings countingMode q adversary =>
  Pr{let result ←
        leanSphincs.Model.runWithRandomPermutation
            (leanSphincs.Model.forgeryGame scheme
              adversary)}[result.won = true ∧
      result.counts.work countingMode ≤ q ∧ result.counts leanSphincs.Model.QueryKind.targetSigningRequests ≤ maxSignings]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.advantage

/--
info: def leanSphincs.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        ℕ → ℕ → Finset leanSphincs.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme maxUsers
    maxSignings countingMode securityBits =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (q : ℕ),
          1 ≤ q →
            ∀ (adversary : leanSphincs.Model.Adversary numUsers PublicKey Message Signature),
              leanSphincs.Model.advantage scheme maxSignings countingMode q adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.StronglyUnforgeable

/-! Seed-recovery resistance (`Model/SeedRecovery.lean`). -/

/--
info: @[reducible] def leanSphincs.Model.SeedAdversary : Type → Type → Type → Type → Type :=
fun Seed PublicKey Message Signature =>
  PublicKey →
    OracleComp (leanSphincs.Model.RandomPermutationOracles + leanSphincs.Model.SigningOracle 1 Message Signature) Seed
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SeedAdversary

/--
info: def leanSphincs.Model.seedRecoveryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature →
        OracleComp leanSphincs.Model.RandomPermutationOracles (Bool × leanSphincs.Model.QueryCounts) :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed)
  match __x with
    | ((publicKey, secretKey), keygenCalls) => do
      let __x ←
        (simulateQ (leanSphincs.Model.countedOracles scheme fun x => secretKey) (adversary publicKey)).run ([], 0)
      match __x with
        | (candidate, _log, counts) => do
          let __x ←
            leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys candidate)
          match __x with
            | ((derivedKey, snd), verifyCalls) =>
              pure
                (decide (derivedKey = publicKey),
                  counts + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.keygen keygenCalls +
                    leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.verifier verifyCalls)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.seedRecoveryGame

/--
info: def leanSphincs.Model.seedRecoveryAdvantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      Finset leanSphincs.Model.QueryKind →
        ℕ → leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme countingMode q adversary =>
  Pr{let z ←
        leanSphincs.Model.runWithRandomPermutation (leanSphincs.Model.seedRecoveryGame scheme adversary)}[match z with
    | (recovered, counts) => recovered = true ∧ counts.work countingMode ≤ q]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.seedRecoveryAdvantage

/--
info: def leanSphincs.Model.SeedRecoveryResistant : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq PublicKey] →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      Finset leanSphincs.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq PublicKey] scheme countingMode securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : leanSphincs.Model.SeedAdversary Seed PublicKey Message Signature),
        leanSphincs.Model.seedRecoveryAdvantage scheme countingMode q adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SeedRecoveryResistant

/-! The costs of the honest parties (`Model/Costs.lean`). -/

/--
info: def leanSphincs.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.withQueryCost

/--
info: def leanSphincs.Model.ownCalls : {Message : Type} → leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl t => leanSphincs.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.ownCalls

/--
info: def leanSphincs.Model.signingRequests : {Message : Type} →
  leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingRequests

/--
info: def leanSphincs.Model.signingCostGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    (PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let __x ←
        simulateQ
            (QueryImpl.ofLift leanSphincs.Model.RandomPermutationOracles
                (OracleComp leanSphincs.Model.RandomPermutationOracles) +
              scheme.sign secretKey)
            (leanSphincs.Model.withQueryCost leanSphincs.Model.signingRequests
              (leanSphincs.Model.withQueryCost leanSphincs.Model.ownCalls (adversary publicKey)))
      match __x with
        | ((message, adversaryCalls), requests) => do
          let __x ←
            leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.sign secretKey message)
          match __x with
            | (answer, calls) => pure (answer, calls, adversaryCalls, requests)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingCostGame

/--
info: def leanSphincs.Model.SignsWithin : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → ℕ → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme maxSignings calls failure =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message),
    Pr{let z ←
            leanSphincs.Model.runWithRandomPermutation
                (leanSphincs.Model.signingCostGame scheme adversary)}[match z with
        | (answer, signerCalls, adversaryCalls, requests) =>
          (answer = none ∨ calls < signerCalls) ∧ adversaryCalls ≤ q ∧ requests ≤ maxSignings] ≤
      failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignsWithin

/--
info: structure leanSphincs.Model.CostsAtMost {Seed PublicKey SecretKey Message Signature : Type}
  (scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
  (keygenCalls verifyCalls : ℕ) : Prop
number of parameters: 8
fields:
  leanSphincs.Model.CostsAtMost.keygen : ∀ (seed : Seed),
      Pr{let z ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.generateKeys seed))}[match z with
          | (_keys, calls) => keygenCalls < calls] =
        0
  leanSphincs.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let z ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[match z with
          | (_accepted, calls) => verifyCalls < calls] =
        0
constructor:
  leanSphincs.Model.CostsAtMost.mk {Seed PublicKey SecretKey Message Signature : Type}
    {scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let z ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.generateKeys seed))}[match z with
            | (_keys, calls) => keygenCalls < calls] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let z ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[match z with
            | (_accepted, calls) => verifyCalls < calls] =
          0) :
    leanSphincs.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.CostsAtMost

/-! Quantum random permutation model (`Model/Quantum/RandomPermutationModel.lean`). -/

/--
info: @[reducible] def leanSphincs.Model.Quantum.Slot : Type :=
Bool × leanSphincs.Model.KeccakState × leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.Slot

/--
info: def leanSphincs.Model.Quantum.permutationOracle : (width : ℕ) →
  Equiv.Perm leanSphincs.Model.KeccakState → Equiv.Perm (Fin width → leanSphincs.Model.Quantum.Slot) :=
fun width σ =>
  let query := fun x =>
    match x with
    | (useInverse, x, y) =>
      have answer := if useInverse = true then (Equiv.symm σ) x else σ x;
      (useInverse, x, Vector.zipWith (fun x1 x2 => x1 ^^^ x2) y answer);
  have twice := ⋯;
  Equiv.piCongrRight fun x => Function.Involutive.toPerm query twice
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.permutationOracle

/--
info: @[reducible] def leanSphincs.Model.Quantum.UnitRegister : Quantum.QReg :=
Quantum.QReg.of Unit
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.UnitRegister

/--
info: @[reducible] def leanSphincs.Model.Quantum.QuantumOracleComp : Quantum.QuantumOracleSpec → Type → Type 1 :=
fun spec α => Quantum.QComp spec leanSphincs.Model.Quantum.UnitRegister leanSphincs.Model.Quantum.UnitRegister α
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QuantumOracleComp

/--
info: @[reducible] def leanSphincs.Model.Quantum.QuantumPermutationOracles : Quantum.QuantumOracleSpec :=
{ Port := ℕ, In := fun width => Quantum.QReg.of (Fin width → leanSphincs.Model.Quantum.Slot),
  Out := fun width => Quantum.QReg.of (Fin width → leanSphincs.Model.Quantum.Slot), Result := fun x => Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QuantumPermutationOracles

/--
info: @[reducible] def leanSphincs.Model.Quantum.classicalOracle : Type → Type → Quantum.QuantumOracleSpec :=
fun Query Answer =>
  { Port := Query, In := fun x => leanSphincs.Model.Quantum.UnitRegister,
    Out := fun x => leanSphincs.Model.Quantum.UnitRegister, Result := fun x => Answer }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.classicalOracle

/--
info: @[reducible] def leanSphincs.Model.Quantum.instAddQuantumOracleSpec_model : Add Quantum.QuantumOracleSpec :=
{
  add := fun left right =>
    { Port := left.Port ⊕ right.Port, In := Sum.elim left.In right.In, Out := Sum.elim left.Out right.Out,
      Result := Sum.elim left.Result right.Result } }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.instAddQuantumOracleSpec_model

/--
info: @[reducible] def leanSphincs.Model.Quantum.ClassicalPermutationOracle : Quantum.QuantumOracleSpec :=
leanSphincs.Model.Quantum.classicalOracle (leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState)
  leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.ClassicalPermutationOracle

/--
info: @[reducible] def leanSphincs.Model.Quantum.QuantumRandomPermutationOracles : Quantum.QuantumOracleSpec :=
leanSphincs.Model.Quantum.QuantumPermutationOracles + leanSphincs.Model.Quantum.ClassicalPermutationOracle
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QuantumRandomPermutationOracles

/--
info: def leanSphincs.Model.Quantum.callClassical : {B : Quantum.QReg} →
  leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState →
    Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles B B leanSphincs.Model.KeccakState :=
fun {B} q =>
  (Quantum.QuantumComp₂.query (Sum.inr q) B (Equiv.punitProd B.carrier).symm).bind fun answer =>
    Quantum.QuantumComp₂.bind (Quantum.QComp.act (Quantum.SubInstrument.relabel (Equiv.punitProd B.carrier))) fun x =>
      Quantum.QuantumComp₂.pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.callClassical

/--
info: def leanSphincs.Model.Quantum.runProb : {spec : Quantum.QuantumOracleSpec} →
  {B : Quantum.QReg} → {α : Type} → ProbComp α → Quantum.QComp spec B B α :=
fun {spec} {B} {α} sampler => simulateQ (Quantum.QComp.coinImpl spec B) sampler
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runProb

/--
info: def leanSphincs.Model.Quantum.runClassical : {B : Quantum.QReg} →
  {α : Type} →
    OracleComp leanSphincs.Model.RandomPermutationOracles α →
      Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles B B α :=
fun {B} {α} algorithm =>
  simulateQ
    (Quantum.QComp.coinImpl leanSphincs.Model.Quantum.QuantumRandomPermutationOracles B + fun q =>
      leanSphincs.Model.Quantum.callClassical q)
    algorithm
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runClassical

/--
info: def leanSphincs.Model.Quantum.permutationRuntime : Equiv.Perm leanSphincs.Model.KeccakState →
  Quantum.QuantumRuntime leanSphincs.Model.Quantum.QuantumRandomPermutationOracles :=
fun σ =>
  { D := leanSphincs.Model.Quantum.UnitRegister, init := Quantum.SubState.basis (),
    step := fun x =>
      match x with
      | Sum.inl width =>
        (Quantum.SubInstrument.relabel (leanSphincs.Model.Quantum.permutationOracle width σ)).frame Unit
      | Sum.inr (leanSphincs.Model.PermutationQuery.forward x) => (Quantum.SubInstrument.pure (σ x)).frame Unit
      | Sum.inr (leanSphincs.Model.PermutationQuery.inverse y) =>
        (Quantum.SubInstrument.pure ((Equiv.symm σ) y)).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.permutationRuntime

/--
info: def leanSphincs.Model.Quantum.runWithRandomPermutation : {α : Type} →
  leanSphincs.Model.Quantum.QuantumOracleComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles α →
    Set α → ENNReal :=
fun {α} game E =>
  (↑(Fintype.card (Equiv.Perm leanSphincs.Model.KeccakState)))⁻¹ *
    ∑ σ,
      ((leanSphincs.Model.Quantum.permutationRuntime σ).evalDist₂ Quantum.LocalSig.Interp.instruments game
          (Quantum.SubState.basis ()))
        E
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runWithRandomPermutation

/-! Quantum strong unforgeability (`Model/Quantum/SufCma.lean`). -/

/--
info: inductive leanSphincs.Model.Quantum.QueryKind : Type
number of parameters: 0
constructors:
leanSphincs.Model.Quantum.QueryKind.signingRequests : leanSphincs.Model.Quantum.QueryKind
leanSphincs.Model.Quantum.QueryKind.targetSigningRequests : leanSphincs.Model.Quantum.QueryKind
leanSphincs.Model.Quantum.QueryKind.direct : leanSphincs.Model.Quantum.QueryKind
leanSphincs.Model.Quantum.QueryKind.keygen : leanSphincs.Model.Quantum.QueryKind
leanSphincs.Model.Quantum.QueryKind.signer : leanSphincs.Model.Quantum.QueryKind
leanSphincs.Model.Quantum.QueryKind.verifier : leanSphincs.Model.Quantum.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QueryKind

/--
info: @[reducible] def leanSphincs.Model.Quantum.QueryCounts : Type :=
leanSphincs.Model.Quantum.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QueryCounts

/--
info: def leanSphincs.Model.Quantum.QueryCounts.work : leanSphincs.Model.Quantum.QueryCounts →
  Finset leanSphincs.Model.Quantum.QueryKind → ℕ :=
fun counts countingMode => ∑ kind ∈ countingMode, counts kind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.QueryCounts.work

/--
info: @[reducible] def leanSphincs.Model.Quantum.SigningOracle : ℕ → Type → Type → Quantum.QuantumOracleSpec :=
fun numUsers Message Signature => leanSphincs.Model.Quantum.classicalOracle (Fin numUsers × Message) (Option Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.SigningOracle

/--
info: @[reducible] def leanSphincs.Model.Quantum.Adversary : ℕ → Type → Type → Type → Type 1 :=
fun numUsers PublicKey Message Signature =>
  (Fin numUsers → PublicKey) →
    leanSphincs.Model.Quantum.QuantumOracleComp
      (leanSphincs.Model.Quantum.QuantumPermutationOracles +
        leanSphincs.Model.Quantum.SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.Adversary

/--
info: structure leanSphincs.Model.Quantum.GameResult : Type
number of parameters: 0
fields:
  leanSphincs.Model.Quantum.GameResult.won : Bool
  leanSphincs.Model.Quantum.GameResult.depth : ℕ
  leanSphincs.Model.Quantum.GameResult.counts : leanSphincs.Model.Quantum.QueryCounts
constructor:
  leanSphincs.Model.Quantum.GameResult.mk (won : Bool) (depth : ℕ) (counts : leanSphincs.Model.Quantum.QueryCounts) :
    leanSphincs.Model.Quantum.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.GameResult

/--
info: @[reducible] def leanSphincs.Model.Quantum.SigningLog : ℕ → Type → Type → Type :=
fun numUsers Message Signature => List ((Fin numUsers × Message) × Option Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.SigningLog

/--
info: def leanSphincs.Model.Quantum.runAdversary : {Seed PublicKey SecretKey Message Signature : Type} →
  {numUsers : ℕ} →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      (Fin numUsers → SecretKey) →
        leanSphincs.Model.Quantum.QuantumOracleComp
            (leanSphincs.Model.Quantum.QuantumPermutationOracles +
              leanSphincs.Model.Quantum.SigningOracle numUsers Message Signature)
            (Fin numUsers × Message × Signature) →
          leanSphincs.Model.Quantum.QuantumOracleComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles
            ((Fin numUsers × Message × Signature) ×
              leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} {numUsers} scheme secretKeys program =>
  leanSphincs.Model.Quantum.runAdversary.go scheme secretKeys program [] 0 0 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runAdversary

/--
info: def leanSphincs.Model.Quantum.runAdversary.go : {Seed PublicKey SecretKey Message Signature : Type} →
  {numUsers : ℕ} →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      (Fin numUsers → SecretKey) →
        {A : Quantum.QReg} →
          Quantum.QComp
              (leanSphincs.Model.Quantum.QuantumPermutationOracles +
                leanSphincs.Model.Quantum.SigningOracle numUsers Message Signature)
              A leanSphincs.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature) →
            leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
              ℕ →
                ℕ →
                  ℕ →
                    Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles A
                      leanSphincs.Model.Quantum.UnitRegister
                      ((Fin numUsers × Message × Signature) ×
                        leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} {numUsers} scheme secretKeys {A} a a_1 a_2 a_3 a_4 =>
  IPFunctor.IFreeM.brecOn (motive := fun {A} a =>
    leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
      ℕ →
        ℕ →
          ℕ →
            Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles A
              leanSphincs.Model.Quantum.UnitRegister
              ((Fin numUsers × Message × Signature) ×
                leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ))
    a
    (@leanSphincs.Model.Quantum.runAdversary.go._f Seed PublicKey SecretKey Message Signature numUsers scheme
      secretKeys)
    a_1 a_2 a_3 a_4
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runAdversary.go

/--
info: @[reducible] def leanSphincs.Model.Quantum.runAdversary.go._f : {Seed PublicKey SecretKey Message Signature : Type} →
  {numUsers : ℕ} →
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
      (Fin numUsers → SecretKey) →
        {A : Quantum.QReg} →
          (a :
              Quantum.QComp
                (leanSphincs.Model.Quantum.QuantumPermutationOracles +
                  leanSphincs.Model.Quantum.SigningOracle numUsers Message Signature)
                A leanSphincs.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature)) →
            IPFunctor.IFreeM.below (motive := fun {A} a =>
                leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
                  ℕ →
                    ℕ →
                      ℕ →
                        Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles A
                          leanSphincs.Model.Quantum.UnitRegister
                          ((Fin numUsers × Message × Signature) ×
                            leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ))
                a →
              leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
                ℕ →
                  ℕ →
                    ℕ →
                      Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles A
                        leanSphincs.Model.Quantum.UnitRegister
                        ((Fin numUsers × Message × Signature) ×
                          leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} {numUsers} scheme secretKeys {A} a f a_1 a_2 a_3 a_4 =>
  (match (motive :=
      (x : Quantum.QReg) →
        (x_1 :
            Quantum.QComp
              (leanSphincs.Model.Quantum.QuantumPermutationOracles +
                leanSphincs.Model.Quantum.SigningOracle numUsers Message Signature)
              x leanSphincs.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature)) →
          leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
            ℕ →
              ℕ →
                ℕ →
                  IPFunctor.IFreeM.below (motive := fun {A} a =>
                      leanSphincs.Model.Quantum.SigningLog numUsers Message Signature →
                        ℕ →
                          ℕ →
                            ℕ →
                              Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles A
                                leanSphincs.Model.Quantum.UnitRegister
                                ((Fin numUsers × Message × Signature) ×
                                  leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ))
                      x_1 →
                    Quantum.QComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles x
                      leanSphincs.Model.Quantum.UnitRegister
                      ((Fin numUsers × Message × Signature) ×
                        leanSphincs.Model.Quantum.SigningLog numUsers Message Signature × ℕ × ℕ × ℕ))
      A, a, a_1, a_2, a_3, a_4 with
    | .(leanSphincs.Model.Quantum.UnitRegister), IPFunctor.IFreeM.pure ⟨⋯, forgery⟩, log, depth, totalSlots,
      signerCalls => fun x => Quantum.QuantumComp₂.pure (forgery, log, depth, totalSlots, signerCalls)
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim op) next, log, depth, totalSlots, signerCalls => fun x =>
      IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim op) fun resp => (x resp).1 log depth totalSlots signerCalls
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inl width) E ℓ) next, log, depth, totalSlots,
      signerCalls => fun x =>
      IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inl width) E ℓ) fun resp =>
        (x resp).1 log (depth + 1) (totalSlots + width) signerCalls
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inr req) E ℓ) next, log, depth, totalSlots,
      signerCalls => fun x =>
      Quantum.QuantumComp₂.bind
        (leanSphincs.Model.Quantum.runClassical
          (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
            (scheme.sign (secretKeys req.1) req.2)))
        fun signed =>
        Quantum.QuantumComp₂.bind (Quantum.QComp.act (Quantum.SubInstrument.relabel ℓ)) fun x_1 =>
          (x { down := signed.1 }).1 (log ++ [(req, signed.1)]) depth totalSlots (signerCalls + signed.2))
    f
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.runAdversary.go._f

/--
info: def leanSphincs.Model.Quantum.forgeryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          leanSphincs.Model.Quantum.Adversary numUsers PublicKey Message Signature →
            leanSphincs.Model.Quantum.QuantumOracleComp leanSphincs.Model.Quantum.QuantumRandomPermutationOracles
              leanSphincs.Model.Quantum.GameResult :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme
    adversary =>
  do
  let keys ←
    Quantum.QComp.pi fun x => do
        let seed ← leanSphincs.Model.Quantum.runProb scheme.sampleSeed
        leanSphincs.Model.Quantum.runClassical
            (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed))
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1.1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).1.2
  let __x ← leanSphincs.Model.Quantum.runAdversary scheme secretKeys (adversary publicKeys)
  match __x with
    | ((user, message, signature), log, depth, totalSlots, signerCalls) => do
      let __x ←
        leanSphincs.Model.Quantum.runClassical
            (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
              (scheme.verify (publicKeys user) message signature))
      match __x with
        | (verified, verifierCalls) =>
          pure
            { won := verified && decide (((user, message), some signature) ∉ log), depth := depth,
              counts := fun kind =>
                match kind with
                | leanSphincs.Model.Quantum.QueryKind.direct => totalSlots
                | leanSphincs.Model.Quantum.QueryKind.signingRequests => List.length log
                | leanSphincs.Model.Quantum.QueryKind.targetSigningRequests =>
                  List.countP (fun entry => decide (entry.1.1 = user)) log
                | leanSphincs.Model.Quantum.QueryKind.keygen => ∑ user, (keys user).2
                | leanSphincs.Model.Quantum.QueryKind.signer => signerCalls
                | leanSphincs.Model.Quantum.QueryKind.verifier => verifierCalls }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.forgeryGame

/--
info: def leanSphincs.Model.Quantum.advantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      {numUsers : ℕ} →
        leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
          ℕ →
            ℕ →
              ℕ →
                Finset leanSphincs.Model.Quantum.QueryKind →
                  ℕ → leanSphincs.Model.Quantum.Adversary numUsers PublicKey Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] {numUsers} scheme depth
    maxSignings maxTotalSignings countingMode q adversary =>
  leanSphincs.Model.Quantum.runWithRandomPermutation (leanSphincs.Model.Quantum.forgeryGame scheme adversary)
    {r |
      r.won = true ∧
        r.depth ≤ depth ∧
          r.counts.work countingMode ≤ q ∧
            r.counts leanSphincs.Model.Quantum.QueryKind.targetSigningRequests ≤ maxSignings ∧
              r.counts leanSphincs.Model.Quantum.QueryKind.signingRequests ≤ maxTotalSignings}
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.advantage

/--
info: def leanSphincs.Model.Quantum.StronglyUnforgeable : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        ℕ → ℕ → ℕ → ℕ → Finset leanSphincs.Model.Quantum.QueryKind → ℕ → ENNReal → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme maxUsers depth
    maxSignings maxTotalSignings countingMode q bound =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (adversary : leanSphincs.Model.Quantum.Adversary numUsers PublicKey Message Signature),
          leanSphincs.Model.Quantum.advantage scheme depth maxSignings maxTotalSignings countingMode q adversary ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Quantum.StronglyUnforgeable

/-! ## The instances of the model

`#print` does not show which instance an operation such as `+` or `=` uses, so an instance added to
`Model/` or `Scheme/` could change a definition above without changing its text. The command lists every
declaration of these modules whose type is a class: a new instance, global, scoped or local, fails it. -/

/--
info: leanSphincs.Model.Quantum.instAddQuantumOracleSpec_model
leanSphincs.Model.Quantum.instDecidableEqQueryKind
leanSphincs.Model.instDecidableEqPermutationQuery
leanSphincs.Model.instDecidableEqPermutationQuery.decEq
leanSphincs.Model.instDecidableEqQueryKind
leanSphincs.Spec.instDecidableEqProfile
-/
#guard_msgs in
open Lean Meta in
run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  let mut found := #[]
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Model).isPrefixOf mod || (`Scheme).isPrefixOf mod do continue
    unless name.isInternal do
      if (← forallTelescopeReducing info.type fun _ body => isClass? body).isSome then
        found := found.push name.toString
  logInfo (String.intercalate "\n" (found.qsort (· < ·)).toList)

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey = 130687 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.standardUsersKey = 30 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.standardUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.standardUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.standardUsersKey = 17 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.standardUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.numChains leanSphincs.standardUsersKey = 40 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.standardUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.standardUsersKey = 375 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey = 33981680 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.automatedUsersKey = 30 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.automatedUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.automatedUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.automatedUsersKey = 30 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.automatedUsersKey = 17 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.automatedUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.automatedUsersKey = 20 := rfl
example : @leanSphincs.Params.numChains leanSphincs.automatedUsersKey = 40 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.automatedUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.automatedUsersKey = 375 := rfl

example : leanSphincs.messageBits = 320 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature, permutations of an accepted verification, and permutations and hash calls of key
generation (`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.standardUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.standardUsersKey signature).length = 6772 :=
  @leanSphincs.Configurations.size_h30 leanSphincs.standardUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.standardUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.standardUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.standardUsersKey f pk message signature = 920 :=
  @leanSphincs.Configurations.keccak256_h30 leanSphincs.standardUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.standardUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey)) _ _ _ seed) = 628748 :=
  @leanSphincs.Configurations.keygen_h30_b20 leanSphincs.standardUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.standardUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 617483 :=
  @leanSphincs.Configurations.keygenCalls_h30_b20 leanSphincs.standardUsersKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.automatedUsersKey signature).length = 6772 :=
  @leanSphincs.Configurations.size_h30 leanSphincs.automatedUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.automatedUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.automatedUsersKey f pk message signature = 920 :=
  @leanSphincs.Configurations.keccak256_h30 leanSphincs.automatedUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.automatedUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey)) _ _ _ seed) = 643825664 :=
  @leanSphincs.Configurations.keygen_h30_b30 leanSphincs.automatedUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.automatedUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 632291328 :=
  @leanSphincs.Configurations.keygenCalls_h30_b30 leanSphincs.automatedUsersKey T rfl rfl rfl rfl f seed

/-! ## The kernel checks every proof

The command fails if the options of `Checks`, or the command line, turn the kernel's type checking
off (`leanSphincs.lean` carries the same guard for the `leanSphincs` library, and `lake comparator`
replays every proof through the kernel in a sandbox independently of `lakefile.toml` or per-file
options). -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
