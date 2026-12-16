# leanSPHINCS: Audit Scope

The purpose of the audit is to provide an independent expert assessment of leanSPHINCS, a stateless
hash-based signature scheme for Ethereum. leanSPHINCS is a variant of SLH-DSA (FIPS 205, the
standardized SPHINCS+). It places FORS (17 trees of height 10) under a three-layer hypertree
(heights 20, 5 and 5) of WOTS+C one-time keys (40 chains of length 16, target sum 375). Its hash
values are Keccak-256 outputs truncated to 20 bytes, and its keys and secrets are derived with
SHAKE256. The scheme is specified in Lean 4 (`formal/Scheme/Spec.lean`), comes with a Lean 4 proof of
its security, and has an on-chain verifier written in Geas EVM assembly (`evm/asm/main.eas`).

The scope covers:

- **the specification:** `formal/Scheme/` (the scheme, Keccak-f[1600], Keccak-256 and SHAKE256);
- **the security model:** `formal/Model/`;
- **the headline theorems:** `formal/Statements/` (security, correctness, costs, and the equivalence
  of the lazy and eager random permutation models);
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
   attacks (SUF-CMA)?
3.  Is the random permutation model (RPM) used in the Lean proofs sound, and is it a common model for the protocols employing sponge-based hash functions?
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
   certificate or computation outside the Lean kernel?
9. Is the EVM verifier a faithful implementation of the verifier of `formal/Scheme/Spec.lean`, with
    Keccak-f[1600] as the permutation? This includes `evm/asm/main.eas`, `evm/asm/ctor.eas`, the Solidity
    wrappers in `evm/src/`, the reference `evm/sphincs.py`, and the test vectors shared with `formal/Tests/`.


The audit does not answer the following questions, as these issues will be covered in separate modules:
1. How do multi-key (multi-user) and quantum adversaries affect the security of the scheme?

