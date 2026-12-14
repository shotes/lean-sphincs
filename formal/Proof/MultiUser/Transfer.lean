module

public import Proof.MultiUser.Plain
public import Proof.Spec.Main
public import Proof.Rpm.Security
public import Proof.Spec.VerifyAccept

@[expose] public section

/-!
# Multi-user security from a multi-user random-oracle bound

A random-oracle bound for `n` users of the two-hash scheme `Rpm.scheme` (`MuRomBound`, in the
adversary's own hash calls) gives multi-user strong unforgeability of the scheme of
`Scheme/Spec.lean` in the counting mode `{direct, sign, verifier}`
(`stronglyUnforgeable_signMode_of_muRom`).

The adversary is cut to `q` own calls of `π` and `π⁻¹` and `q` signing requests: a run that it
wins with work at most `q` in the mode has at most that many of each, so the cut adversary wins it
too, in the game without counts (`prEvent_forgeryGame_le_plain`). The scheme of
`Scheme/Spec.lean` is the proofs' scheme `Rpm.rpmScheme` in a byte encoding (`Spec.encoding`),
user by user (`Encoding.prEvent_users_le`), and `n` users of `rpmScheme` are `n` users of
`Rpm.scheme` with the two hashes over `π` (`usersWithWin_rpmScheme`). The game of these makes at
most `usersCalls` calls of `π` and `π⁻¹` on every path, so the transfer to the random-oracle model
loses at most `usersCalls² / 2^509` (`forgeryGame_le_rom`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser

open Model Transfer Rpm Rpm.Cost

/-- A bound on the calls of `π` and `π⁻¹` of the game of `n` users, on every path, with an adversary
that itself makes at most `q` calls of `π` and `π⁻¹` and at most `q` signing requests: key
generation for each user (`n · keygenCost`), the adversary's calls (`q`), the signer for each
request (`signCost · q`) and the verification of the forgery (`verifierCost`). -/
def usersCalls (P : Params) (n q : ℕ) : ℕ :=
  letI := P
  n * keygenCost + (q + signCost * q) + verifierCost

section Rpm

variable [Params]

/-- A forgery of `n` users of `rpmScheme` as a forgery of `n` users of `Rpm.scheme`. -/
def packForgery {n : ℕ} (forgery : Fin n × Message × Signature) : Fin n × SignedMessage :=
  (forgery.1, ⟨forgery.2.1, forgery.2.2⟩)

/-- `n` users of `rpmScheme` with the signature limit for the forgery's user are `n` users of
`Rpm.scheme` with the two hashes computed over `π`, forgeries read through `packForgery`. -/
theorem usersWithWin_rpmScheme (n : ℕ) :
    usersWithWin rpmScheme n signatureLimit =
      ((Rpm.scheme.users n).overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)).comap packForgery := by
  simp only [usersWithWin, SchemeWithWin.comap, SchemeWithTwoHashes.overPermutation,
    SchemeWithTwoHashes.users, SchemeWithWin.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · funext seeds
    rw [simulateQ_map, simulateQ_mOfFn]
    simp only [rpmScheme_generateKeys]
    rfl
  · funext secretKeys request
    exact rpmScheme_sign _ _
  · funext publicKeys forgery
    exact rpmScheme_verify _ _ _
  · funext log forgery
    simp [usersWinning, Rpm.scheme, packForgery, SigningTranscript.Valid,
      SigningTranscript.Contains]

/-- The game of `n` users of `Rpm.scheme` over `π`, with an adversary that itself makes at most `q`
calls of `π` and `π⁻¹` and at most `q` signing requests on every path, makes at most
`usersCalls n q` calls of `π` and `π⁻¹` on every path. -/
theorem usersGame_cost (n q : ℕ)
    (main : (Fin n → PublicKey) →
      OracleComp (RandomPermutationOracles + ((Fin n × Message) →ₒ Option Signature))
        (Fin n × SignedMessage))
    (hq : ∀ pks, QueryCostAtMost (main pks) ownCalls q)
    (hn : ∀ pks, QueryCostAtMost (main pks) signingRequests q) :
    QueryCostAtMost (forgeryGameWithWin ((Rpm.scheme.users n).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)) main) permutationCallCost
        (usersCalls ‹Params› n q) := by
  refine forgeryGameWithWin_cost _ main (fun seeds ↦ ?_) (fun secretKeys request ↦ ?_)
    (fun publicKeys forgery ↦ ?_) hq hn
  · show QueryCostAtMost (simulateQ _ (splitKeys <$> Fin.mOfFn n _)) _ _
    rw [simulateQ_map, simulateQ_mOfFn]
    refine isWeightBound_map _ (queryCostAtMost_mOfFn _ _ n _ fun u ↦ ?_)
    have h := rpm_keygen_cost (seeds u)
    rw [rpmScheme_generateKeys] at h
    exact h
  · exact rpmScheme_sign (secretKeys request.1) request.2 ▸
      rpm_sign_cost (secretKeys request.1) request.2
  · exact rpmScheme_verify (publicKeys forgery.1) forgery.2.message forgery.2.signature ▸
      rpm_verify_cost (publicKeys forgery.1) forgery.2.message forgery.2.signature

/-- From the random-oracle bound of `n` users: an adversary against `n` users of `rpmScheme` that
itself makes at most `q` calls of `π` and `π⁻¹` and at most `q` signing requests on every path wins
the game of `usersWithWin` with probability at most `ε q + usersCalls² / 2^509`. -/
theorem usersWithWin_rpmScheme_le (n q : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound shakePrefix Rpm.scheme n ε)
    (adversary : Adversary n PublicKey Message Signature)
    (hq : ∀ pks, QueryCostAtMost (adversary pks) ownCalls q)
    (hn : ∀ pks, QueryCostAtMost (adversary pks) signingRequests q) :
    Pr{let b ← runWithRandomPermutation
        (forgeryGameWithWin (usersWithWin rpmScheme n signatureLimit) adversary)}[b = true] ≤
      ε q + ((usersCalls ‹Params› n q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let main := fun pks ↦ packForgery <$> adversary pks
  have hq' : ∀ pks, QueryCostAtMost (main pks) ownCalls q := fun pks ↦ isWeightBound_map _ (hq pks)
  have hn' : ∀ pks, QueryCostAtMost (main pks) signingRequests q :=
    fun pks ↦ isWeightBound_map _ (hn pks)
  obtain ⟨h1, -⟩ := forgeryGame_le_rom keccakReading shakeXofReading (Rpm.scheme.users n) main _
    (usersGame_cost n q main hq' hn')
  rw [usersWithWin_rpmScheme, forgeryGameWithWin_comap]
  refine h1.trans (add_le_add ?_ le_rfl)
  exact hrom q _ fun pks ↦ romAdvOf_advHashCalls keccakReading shakeXofReading main q pks (hq' pks)

end Rpm

/-! ## The scheme of `Scheme/Spec.lean` -/

open Spec in
/-- For the scheme of `Scheme/Spec.lean` and `n` users, from the random-oracle bound of `n` users of
`Rpm.scheme`: the adversary cut to `c` own calls of `π` and `π⁻¹` and `c` signing requests wins the
game without counts with probability at most `ε c + usersCalls² / 2^509`. -/
theorem plainUsersGame_spec_le (p : Profile) (n c : ℕ) (ε : ℕ → ℝ≥0∞)
    (hrom : MuRomBound (@shakePrefix p.params) (@Rpm.scheme p.params) n ε)
    (adversary : Adversary n Bytes (Vector UInt8 MSG_LEN) Bytes) :
    Pr{let b ← runWithRandomPermutation
        (plainUsersGame (scheme p) n p.limit fun pks ↦ truncate (adversary pks) c c)}[b = true] ≤
      ε c + ((usersCalls p.params n c : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  have hlimit : @signatureLimit p.params = p.limit := by cases p <;> rfl
  let B : Adversary n Bytes (Vector UInt8 MSG_LEN) Bytes := fun pks ↦ truncate (adversary pks) c c
  have hrpm := @usersWithWin_rpmScheme_le p.params n c ε hrom
    ((encoding p).usersAdversary B)
    (fun pks ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _ (translate_ownCalls _ _)
      (truncate_permutationCost _ _ _)))
    (fun pks ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_signingRequests _ _) (truncate_signingCost _ _ _)))
  rw [hlimit] at hrpm
  refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
    (encoding p).prEvent_users_le (fun σ pk f L hv hw ↦ ?_) σ p.limit B) hrpm
  -- a forgery that wins for the scheme of `Scheme/Spec.lean` decodes to one that wins for
  -- `rpmScheme` (as in `Spec.stronglyUnforgeable_of_rpm`)
  dsimp only [encoding] at hv hw ⊢
  obtain ⟨-, hsig⟩ := verify_lengths _ _ _ _ hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey p.params pk)
      (encMessage (decMessage f.1))
      (@encSignature p.params (decSignature p f.2))) = true := by
    rw [encMessage_decMessage, encSignature_decSignature p _ hsig]
    exact hv
  rw [verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ)
    (hashesAgree_of p σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · have := congrArg encMessage h1
    rw [encMessage_decMessage, encMessage_decMessage] at this
    exact Vector.toList_inj.mp this
  · show Option.map (@encSignature p.params) x.2 = some f.2
    rw [show x.2 = some (decSignature p f.2) from h2, Option.map_some,
      encSignature_decSignature p _ hsig]

/-- The work in the mode `{direct, sign, verifier}`. -/
theorem sum_signMode (c : QueryCounts) :
    ∑ kind ∈ ({.direct, .sign, .verifier} : Finset QueryKind), c kind =
      c .direct + (c .sign + c .verifier) := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

open Spec in
/-- Multi-user strong unforgeability of the scheme of `Scheme/Spec.lean` for `p`, in the counting
mode `{direct, sign, verifier}`, from a random-oracle bound for `n` users of `Rpm.scheme`: for every
number of users `n` from 1 to `maxUsers`, every adversary in the random-oracle experiment of `n`
users that itself makes at most `q` hash calls on every path wins with probability at most `ε n q`
(`MuRomBound`); and the minimum of 1 and `ε n q` plus the loss `usersCalls² / 2^509` of the
transfer from the random oracles to `π` is at most `q · 2^-bits`, for `1 ≤ n ≤ maxUsers` and
`q ≥ 1` (a probability is at most 1, so the bound only matters below 1). -/
theorem stronglyUnforgeable_signMode_of_muRom (p : Profile) {maxUsers bits : ℕ}
    (ε : ℕ → ℕ → ℝ≥0∞)
    (hrom : ∀ n, 1 ≤ n → n ≤ maxUsers →
      MuRomBound (@shakePrefix p.params) (@Rpm.scheme p.params) n (ε n))
    (harith : ∀ n, 1 ≤ n → n ≤ maxUsers → ∀ q, 1 ≤ q →
      min 1 (ε n q + ((usersCalls p.params n q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    Model.StronglyUnforgeable (scheme p) maxUsers p.limit {.direct, .sign, .verifier}
      bits := by
  intro n hn1 hn2 q hq adversary
  refine (le_min (prEvent_le_one _) ?_).trans (harith n hn1 hn2 q hq)
  calc advantage (scheme p) p.limit {.direct, .sign, .verifier} q adversary
      ≤ Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adversary)}[
          r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ q ∧
            r.counts .signTarget ≤ p.limit] :=
        prEvent_mono_of_support _ _ _ fun r _ hr ↦ by
          obtain ⟨hw, hwork, ht⟩ := hr
          simp only [QueryCounts.work] at hwork
          rw [sum_signMode] at hwork
          exact ⟨hw, by omega, by omega, ht⟩
    _ ≤ Pr{let b ← runWithRandomPermutation (plainUsersGame (scheme p) n p.limit
          fun pks ↦ truncate (adversary pks) q q)}[b = true] :=
        prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
          prEvent_forgeryGame_le_plain (scheme p) adversary q q p.limit σ
    _ ≤ ε n q + ((usersCalls p.params n q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
        plainUsersGame_spec_le p n q (ε n) (hrom n hn1 hn2) adversary

open Spec in
/-- `stronglyUnforgeable_signMode_of_muRom` with the cost of the verification taken off the budget:
an accepting verification makes exactly 920 calls of `π` (`Spec.verify_accept_calls`), so on a run
won with work at most `q` in the mode `{direct, sign, verifier}` the adversary makes at most
`q - 920` own calls of `π` and `π⁻¹` and at most `q - 920` signing requests, and for `q < 920` no
run is won within the budget. The hypothesis on the bounds: the minimum of 1 and
`ε n (q - 920)` plus the loss `usersCalls² / 2^509` (at `q - 920`) is at most `q · 2^-bits`, for
`1 ≤ n ≤ maxUsers` and `q ≥ 920`. -/
theorem stronglyUnforgeable_signMode_of_muRom_accept (p : Profile) {maxUsers bits : ℕ}
    (ε : ℕ → ℕ → ℝ≥0∞)
    (hrom : ∀ n, 1 ≤ n → n ≤ maxUsers →
      MuRomBound (@shakePrefix p.params) (@Rpm.scheme p.params) n (ε n))
    (harith : ∀ n, 1 ≤ n → n ≤ maxUsers → ∀ q, 920 ≤ q →
      min 1 (ε n (q - 920) + ((usersCalls p.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    Model.StronglyUnforgeable (scheme p) maxUsers p.limit {.direct, .sign, .verifier}
      bits := by
  intro n hn1 hn2 q _ adversary
  have hV : AcceptCost (scheme p) 920 := fun σ pk m sig ↦ verify_accept_calls p σ pk m sig
  unfold advantage
  by_cases hq : 920 ≤ q
  · refine (le_min (prEvent_le_one _) ?_).trans (harith n hn1 hn2 q hq)
    refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ (fun b ↦ b = true) fun σ ↦
      (prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans
        (prEvent_forgeryGame_le_plain (scheme p) adversary (q - 920) (q - 920) p.limit σ))
      (plainUsersGame_spec_le p n (q - 920) (ε n) (hrom n hn1 hn2) adversary)
    have := le_verifier_of_users_win hV σ adversary r hr hw.1
    obtain ⟨hwon, hs, ht⟩ := hw
    simp only [QueryCounts.work] at hs
    rw [sum_signMode] at hs
    exact ⟨hwon, by omega, by omega, ht⟩
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame (scheme p) adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_) (le_trans ?_ bot_le)
    · have := le_verifier_of_users_win hV σ adversary r hr hw.1
      have hs := hw.2.1
      simp only [QueryCounts.work] at hs
      rw [sum_signMode] at hs
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

end leanSphincs.MultiUser

end
