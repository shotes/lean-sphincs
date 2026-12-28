# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of LeanSPHINCS. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, seed-recovery resistance, the costs of the honest parties; under `Model/Quantum/`, the quantum random permutation model and strong unforgeability against quantum adversaries. |
| [`Scheme/`](Scheme) | The specification of leanSPHINCS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random
  permutation model, at 159 bits, for one user. See [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `multiUserUnforgeabilityStandardSignMode` and `multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`):
  strong unforgeability for the multi-user setting: for up to `2^10`, `2^20`, `2^30` and `2^40` users (see
  [`SECURITYMODEL.md`](SECURITYMODEL.md) for more details).
- `qrpmUnforgeabilityStandard`, `qrpmUnforgeabilityAutomated`, `multiUserQrpmUnforgeabilityStandard` and
  `multiUserQrpmUnforgeabilityAutomated` (`Statements/QuantumSecurity.lean`): strong unforgeability against a quantum
  adversary in the quantum random permutation model, for one user and for up to `2^40` users. Each gives an explicit
  bound on the success probability in terms of the number `q` of queries, summed over all rounds, and the number
  `depth` of rounds; the multi-user theorems allow every user to sign up to its limit (see [`SECURITYMODEL.md`](SECURITYMODEL.md)
  for the game).
- `seedRecoveryStandardUsers` and `seedRecoveryAutomatedUsers` (`Statements/SeedRecovery.lean`): seed-recovery
  resistance under chosen-message attacks in the random permutation model, at 236 bits, with no limit on signing
  requests: an adversary cannot find a seed for a given public key.
- `correctness` (`Statements/Correctness.lean`): for a seed and a message, the signer returns a valid signature, except
  with negligible probability.

### Performance

- `fixedCostsStandardUsers` and `fixedCostsAutomatedUsers` (`Statements/Costs.lean`): worst-case costs of key
  generation and of verification.
- `signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`): worst-case cost of
  signing a message that an adversary chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The security game (with several users), what it means that the notions are stated in the random permutation model,
the definition of bits of security, the multi-user theorems, users of both profiles, seed-recovery resistance, the
budgets of correctness and of the cost of signing, and the game for quantum adversaries are explained in
[`SECURITYMODEL.md`](SECURITYMODEL.md).

[`MODELING.md`](MODELING.md) has the guidelines for defining and stating security notions; contributors, human or
agent, should read it before changing `Model/`, `Scheme/` or `Statements/`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
lake build Challenge  # the statements of Challenge.lean, with `sorry` proofs
lake env lean --run scripts/CheckChallenge.lean   # Challenge.lean states the theorems that leanSphincs proves
lake env lean --run scripts/CheckKernel.lean      # the kernel checks every declaration of leanSphincs again
lake comparator       # sandboxed statement, axiom, and kernel check against Challenge.lean (needs bwrap)
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there, and `Model/` and `Scheme/` declare no instance other than those it
lists) and the known answers of `Tests/`.

`Challenge.lean` (configured by `comparator.json`) states all 17 headline theorems using only `Model/` and
`Scheme/Spec.lean`, with no `Proof/` imports. Running `lake comparator` independently verifies in a `bwrap`
sandbox that `leanSphincs` proves those exact statements using only `[propext, Quot.sound, Classical.choice]`,
closing `lake build`-only gaps such as `debug.skipKernelTC` or instance/delaborator overrides in `Proof/`.
(`leanchecker-paranoid` and `lean4lean` also accept the export, whereas full `--paranoid` currently fails on
Lean 4.36.0 due to a stack overflow in `nanoda` and rejections in `con-leche`/`con-ron`.)

`scripts/CheckChallenge.lean` and `scripts/CheckKernel.lean` run two parts of `lake comparator` without its
sandbox, from the files `lake build` wrote, and CI runs them on every change to `formal/`. The first fails if a
statement of `Challenge.lean`, or a definition it is stated with, differs from the one in `leanSphincs`; it takes
about 10 seconds. The second sends every declaration of `Model/`, `Scheme/`, `Statements/` and `Proof/` to the
kernel again; it takes about 2.5 minutes in 8 threads, and does not check Mathlib or the other packages again.
The guards of `leanSphincs.lean` and `StatementsCheck.lean`, and `scripts/check.py`, see `debug.skipKernelTC`
only where a file, `lakefile.toml` or the command line sets it. A command that adds a declaration with the
kernel check off for that one declaration passes them; `CheckKernel.lean` and `lake comparator` reject it.
`lake comparator` runs nightly on `main`.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H30/`
(`B30` at 33,981,680 signatures, `B20` at 130,687 signatures including its tail heavy cover) and
`Proof/LifetimesH30.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
