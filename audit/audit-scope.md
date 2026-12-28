# leanSPHINCS: Audit Scope

The purpose of the audit is to provide an independent expert assessment of leanSPHINCS, a stateless
hash-based signature scheme for Ethereum. leanSPHINCS is a variant of SLH-DSA (FIPS 205, the
standardized SPHINCS+). It places FORS (17 trees of height 10) under a three-layer hypertree
(heights 20, 5 and 5) of WOTS+C one-time keys (40 chains of length 16, target sum 375). Its hash
values are Keccak-256 outputs truncated to 20 bytes, and its keys and secrets are derived with
SHAKE256. The secrets are then hashed with Keccak-256: each one-time chain and FORS leaf starts from a
secret, and the randomizer of a message is keyed with the secret `prf`. The message digest uses 200 bits
of an untruncated Keccak-256 output. The scheme is specified in Lean 4 (`formal/Scheme/Spec.lean`),
comes with Lean 4 proofs of its security against classical adversaries in the random permutation model, for one user and for up to 2^40 users, and against quantum
adversaries in the quantum random permutation model, and has an on-chain verifier written in Geas EVM
assembly (`evm/asm/main.eas`).

The scope covers:

- **the specification:** `formal/Scheme/` (the scheme, Keccak-f[1600], Keccak-256 and SHAKE256);
- **the security model:** `formal/Model/`, including the quantum model in `formal/Model/Quantum/` and
  the external definitions it depends on (VCVio's quantum computations and runtime), as named in the
  module docstrings, together with `formal/SECURITYMODEL.md`, which explains the model;
- **the headline theorems:** `formal/Statements/`: classical strong unforgeability for one user and
  for up to 2^10, 2^20, 2^30 and 2^40 users (`Security.lean`), strong unforgeability against quantum
  adversaries for one user and for up to 2^40 users (`QuantumSecurity.lean`), seed-recovery resistance
  (`SeedRecovery.lean`), correctness, costs, and the equivalence of the lazy and eager random
  permutation models;
- **the proofs:** `formal/Proof/`, with `AxiomsCheck.lean`, `StatementsCheck.lean` and the known-answer
  tests in `formal/Tests/`;
- **the EVM verifier:** `evm/asm/main.eas`, `evm/asm/ctor.eas`, the assembled bytecode in
  `evm/bytecode/`, and the Solidity wrappers in `evm/src/`;
- **the Python reference:** `evm/sphincs.py`, which produces the test vectors that link the Lean
  specification to the EVM verifier.

The audit aims to answer, with evidence, the following questions.

1. Is the signature scheme (its syntax, functionality, properties and limitations) a good fit for
   the intended use, transaction signing on Ethereum? The application must enforce a per-key limit
   of 130,687 signing requests for standard users and 33,981,680 for automated users. Repeated requests
   and requests that return no signature count toward the limit.
2. Is the security game in Lean a correct instantiation of strong unforgeability under chosen-message
   attacks (SUF-CMA)? Are the  bounds on the adversary's work   defined appropriately?
3. Is the random permutation model (RPM) used in the Lean proofs a reasonable heuristic, and is it a common model for the protocols employing sponge-based hash functions?
4. What evidence justifies instantiating the random permutation with Keccak-f[1600], so that SUF-CMA
   carries over to the scheme over the real permutation?
5. Does the proven security level provide an adequate security margin if the security properties of
   Keccak-f[1600] degrade because of improved attacks?
6. Do the Lean statements prove the claim: SUF-CMA with forgery probability at most q / 2^159 for
   the stated signing request limits? Is the counting mode `{direct, verifier}` (q counts the adversary's
   calls of the permutation and its inverse, and the calls of the final verification; key
   generation and the signer are not charged) an appropriate measure of the adversary's work?
7. Does the Lean proof assume anything about the security of the underlying components beyond the
   random permutation model?
8. Does the Lean proof rely on any unproven hypothesis or non-standard axioms, or on any
   certificate or computation outside the Lean kernel? This includes the multi-user, quantum and
   seed-recovery theorems and the external definitions their statements depend on.
9. Is the EVM verifier a faithful implementation of the verifier of `formal/Scheme/Spec.lean`, with
    Keccak-f[1600] as the permutation? This includes `evm/asm/main.eas`, `evm/asm/ctor.eas`, the Solidity
    wrappers in `evm/src/`, the reference `evm/sphincs.py`, and the test vectors shared with `formal/Tests/`.

Multi-user security (`Statements/Security.lean`, `multiUserUnforgeabilityStandardSignMode` and
`multiUserUnforgeabilityAutomatedSignMode`):

10. Is the multi-user game an adequate model of a deployment in which many keys share the same Keccak-f[1600]?
    In the game every user has its own uniformly random seed, all users share one permutation and use
    one profile, the adversary may request signatures from every user and wins with a fresh forgery
    for any of them, no user is corrupted (no secret key or seed is revealed), and only the
    signing requests for the user of the forgery are limited.
11. Do the Lean statements prove the bits-of-security claims for both profiles for up to $2^{40}$ users? Is
    the counting mode `{direct, signingRequests, verifier}`, which charges one unit per signing
    request to any user, an appropriate measure of the adversary's work, and how do these levels compare with those of
    the single-user theorems, which are stated in another counting mode?
12. Is the argument of `SECURITYMODEL.md` that security for users of both profiles sharing one
    permutation follows from security for each profile alone correct, and under which counting modes?


Quantum security (`Statements/QuantumSecurity.lean`):

13. Is the quantum random permutation model (QRPM) of `Model/Quantum/` a reasonable heuristic, and is it a common model
    for quantum adversaries against sponge-based constructions?  Does the meaning of
    the quantum game depend correctly on the external definitions (VCVio) it uses?
14. Is the quantum SUF-CMA game a correct quantum counterpart of the classical game:
    the freshness of the forgery, how the adversary's classical output is obtained, and what is counted and charged? Is counting the depth (rounds) and the
    queries (parallel slots, whose number may vary from round to round), rather than quantum gates and memory, an appropriate
    measure of a quantum adversary? The theorems bound four quantities separately: the number of rounds `depth`, the work `q`, which
    counts only the queries of $\pi$ and $\pi^{-1}$ (counting mode `{.direct}`), the signing requests to all users
    (`maxTotalSignings`, $2^{40}$ times the per-key signing limit in the multi-user theorems), and the signing requests
    for the forged user (`maxSignings`). Unlike in the classical multi-user theorems, signing requests are capped
    separately rather than counted as work. The `1/2` guarantees limit the depth to $2^{40}$ and `q` to a bound specific
    to each theorem. Is that the right split?
15. Do the Lean statements prove the claimed bounds, and what security level do they give?  How do the bounds compare with the best known quantum attacks (Grover search over 160-bit
    values, with and without many targets, at a given depth) and with the levels a quantum-resistant
    scheme for Ethereum should reach?
16. Do the evidence and the margin asked for in questions 4 and 5 hold for quantum adversaries: is
    there quantum cryptanalysis of Keccak-f[1600], or a structural property of the permutation, that
    the quantum random permutation model does not capture?

Seed recovery (`Statements/SeedRecovery.lean`):

17. Is the seed-recovery game (the adversary sees the public key, requests any number of signatures,
    and outputs a seed that re-derives the public key) a meaningful notion for the intended use, and
    do the Lean statements prove $236$ bits of resistance in the mode `{direct, signer, verifier}`?

The audit does not answer the following questions:

1. Properties beyond strong unforgeability, such as the BUFF properties (exclusive ownership,
   message-bound and non-resignability), which the scheme does not claim (`SECURITYMODEL.md`).
2. The derivation of key-generation seeds in wallets, for example from a BIP-39 recovery phrase.
