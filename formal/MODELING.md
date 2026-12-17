# Modeling guidelines for security statements

This file guides how security notions are defined in `formal/Model/` and stated in
`formal/Statements/`, and how they relate to the scheme in `formal/Scheme/`. It is mostly
targeted at agents, but human contributors should read it as well.

It can also help a reader of the formalization, since it explains why things are where they are.
A reader who wants to find something should start elsewhere: [`README.md`](README.md) says what
each folder holds and lists the headline theorems with what each one says, and
[`SECURITYMODEL.md`](SECURITYMODEL.md) explains the unforgeability notion they are stated in (the
game, what counts as the adversary's work, bits of security).

It does not constrain the actual proofs under `formal/Proof/`.

A reviewer likely reads `Scheme/`, `Model/` and `Statements/` and nothing else.
Consequently, what goes in there should be as easy to read and understand as possible, very clear
and self-contained:

- Whatever they need in order to believe a headline theorem means what it says should be in those
  three folders, or in an external dependency that those folders name.
- The headline theorems should be enough to assess whether the scheme works and is secure.
- External dependencies can be part of the model, and a reviewer then has to trust or check
  them: e.g., the meaning of a quantum game may depend on VCVio's `QComp` and `QuantumRuntime`.
  Such dependencies should be stated explicitly: the module docstring of a `Model/` file that
  builds on one should name the external definitions its meaning depends on.

## 1. What belongs where

[`README.md`](README.md) says what each folder holds. The guidelines behind that layout:

- `Scheme/` should hold the specification of leanSPHINCS itself and of the primitives it is built
  from (Keccak-f and the sponges over it): what an implementation has to match. It should contain
  no security notions and no proofs. The scheme is `Spec.scheme` (`Scheme/Spec.lean`), a value of
  the type `Model.SignatureScheme`, which fixes the interface (seed sampling, key generation,
  signing, verification) and which oracles the algorithms may call. That type is part of
  `Model/`; `Scheme/` builds on it, not the other way round.
- `Model/` should hold all definitions relevant to modeling security notions. "Security notion"
  is meant in a broad sense and covers:
  - the syntax: what a signature scheme is (`Model.SignatureScheme`);
  - correctness;
  - unforgeability;
  - the costs of the honest parties, since they enter the bit-security levels.

  For correctness and unforgeability, this includes the games, the winning conditions, what is
  counted, and the predicates.

  The theorems we are after are statements in an idealized model such as the random permutation
  model (RPM), and the notions have to be formalized so that such theorems can be stated. For
  this, everything is defined relative to an oracle `π` and its inverse `π⁻¹`: the algorithms of a
  scheme and the games are computations that may call `π` and `π⁻¹`, and an advantage or a
  predicate fixes how they are answered, for instance by a random permutation and its inverse.
  This relativized formulation is part of the model, together with how the oracles are answered
  and how an adversary accesses them, so all of it belongs in `Model/`. §2 says more on this.

  Up to explicit external dependencies (currently VCVio and Mathlib), `Model/` is the single
  source of truth for these definitions: no other folder of this repository defines a part of the
  model or claims to.
- `Statements/` should hold the headline theorems: what is claimed about `Spec.scheme`, in terms
  of the notions of `Model/`.
- A definition that exists only for the proofs should live in `Proof/`, even if it resembles a
  model object. This includes helper models that proofs use internally, such as hybrid games:
  they are not part of the model in the sense above, and no headline statement should depend on
  them.
- `Model/` should contain no lemmas beyond what is needed to state definitions.
- Definitions that are only relevant for quantum security should go under `Model/Quantum/`. The
  quantum part may reference the classical part, whereas the classical part should be
  self-contained, so a reader only interested in classical security does not need to read the
  quantum parts.

## 2. The scheme

The leanSPHINCS scheme is meant to use Keccak-256 and SHAKE256 as its hash functions. To allow a
security analysis in the random permutation model (RPM), this is formally modeled by describing
`Spec.scheme` (`Scheme/Spec.lean`) relative to a permutation `π` of the Keccak state, and making
the construction of Keccak-256 and SHAKE256 from `π` part of the scheme. With `π` set to Keccak-f
this is the scheme that is deployed; a security notion decides how `π` is chosen.

`Spec.scheme` is a `Model.SignatureScheme`, for either profile (`standard` or `automated`). Its
only randomness is the seed from which a key is generated.

A security notion and each theorem about it should be explicit about the model it is in: the
random permutation model (RPM), where `π` is a random permutation, or the random oracle model
(ROM), where Keccak-256 and SHAKE256 themselves are random oracles; likewise for their quantum
counterparts (QRPM, QROM).

Because the theorems are meant to hold in the RPM, the probability in a notion has to be taken
over the choice of `π` together with all other randomness, for an adversary that is fixed
before `π` is chosen. This is why the choice of `π` should be made inside the advantage or the
predicate, while the games are written relative to `π`. A predicate for a single `π` would
quantify over adversaries that may depend on `π`, and the theorem in the RPM could not be
stated from it.

A reader should be able to tell from a definition which model it is in. The docstring of an
advantage or a predicate, and of each headline theorem about it, should therefore name the
model, even if the module docstring already does.

Note: there are currently no headline statements in the (Q)ROM; random oracles appear only as
helpers inside proofs. An adversary in the (Q)RPM is strictly more powerful than one in the
(Q)ROM: it can query `π` itself, not only the hash functions built from it.

The scheme is also defined in a way that is more amenable to the (Q)RPM than to the (Q)ROM: the
construction of the hashes from `π` is part of `Spec.scheme`, so a notion in the (Q)ROM cannot
use `Spec.scheme` as it stands and has to adjust it. Such adjustments should be explained
explicitly, and may need explicit theorems that tie the adjusted object to the actual
`Spec.scheme`.

## 3. The classical model

The reference notion is `Model.StronglyUnforgeable` (`Model/SufCma.lean`): strong unforgeability
against a classical adversary in the random permutation model, in the multi-user setting.
[`SECURITYMODEL.md`](SECURITYMODEL.md) explains it: the game, what counts as the adversary's
work, and how bits of security are defined. Every other unforgeability notion is best understood,
and should be explained, as a departure from it.

A new notion should, if applicable, make clear where it stands on each of these points:

| Point | The classical notion | A new notion should say |
|---|---|---|
| Users | One game covers any number of users; one user is the case `numUsers = 1`. | How users are handled. |
| The scheme in the game | The game takes a `Model.SignatureScheme` and runs key generation, signing and verification itself, against the same `π` as the adversary. | How the scheme and the honest algorithms enter the game. |
| The idealized primitive | `π` is sampled lazily; this is proved equivalent to sampling a uniformly random permutation up front (`Statements/RandomPermutationModel.lean`). | How the primitive is sampled and accessed. |
| Freshness | A forgery is fresh if the signing oracle never answered this message for this user with this signature. | What counts as a fresh forgery. |
| What is counted | The game does not restrict the adversary. It counts the work of each run by kind (`QueryKind`), in calls of the permutation, including the calls made by the honest parties. The adversary's own computation is not counted. | What is counted, and in which unit. |
| What is charged | A counting mode selects which kinds are charged to the adversary's budget `q`. | Which of the counted work is charged to the adversary, in particular the work of the honest parties. |
| Signing limits | `maxSignings` limits only the signing requests for the user of the forgery. | Which signing requests are limited. |
| Budgets | The work budget `q` and `maxSignings` are both part of the winning event. | Whether budgets are part of the event. |
| The bound | `k` bits of security means `advantage ≤ q · 2^-k` for every `q ≥ 1`. The number is only meaningful together with the counting mode. | The shape of the bound, and how it relates to bits of security as defined here. |

The cost bounds of `Statements/Costs.lean` relate counting modes to each other: for example, a
verification makes at most 920 calls, so 159 bits in the mode `{direct, verifier}` give the bound
`(q + 920) · 2^-159` in the mode `{direct}`.

## 4. Statements

- Every hypothesis and every constant in a headline theorem should be explained in its docstring.
- The docstring of a headline theorem should explain what the theorem says, not how it is proved:
  it should not mention proof strategies or facts that only matter for the proof.
- Everything a reader has to unfold in order to know what a headline theorem says should be
  defined in `Model/` or `Scheme/` (or in an external dependency), never in `Proof/`.
  This applies transitively: to the definitions the theorem mentions, the definitions those
  mention, and so on. In particular, no file under `Model/` or `Scheme/` should import a file
  under `Proof/`.
- A statement should say which work its parameters measure, and what is not charged at all. If
  the work of the honest parties is not counted, or is absorbed in a constant of the bound, the
  docstring should say so.
- Where there are statements about the same kind of security at different generality (for one
  user and for many, for sequential and for parallel access), a headline statement should say how
  the notions they use relate: for example, that the many-user notion with one user is the
  one-user notion. It should be stated for those notions themselves, not only for a more abstract
  game that both are built from.
- If a general theorem, at the special case, gives a weaker bound than the special theorem, its
  docstring should say so.

## 5. Quantum adversaries

Notions and statements for quantum adversaries should, where possible, follow the same blueprint
as the classical ones (§3). This means:

- Where applicable, the game should collapse to the corresponding classical one if every query
  of the adversary is classical. The collapse concerns the game and its advantage, not the
  security predicate built on them, since bits of security are defined differently for quantum
  adversaries (see below). It may hold only up to differences in which kinds of budget exist and
  which of them are counted; those differences should be stated. A theorem stating the collapse
  is not required, but it is useful; if there is one, it should be a headline statement, not a
  lemma under `Proof/`.
- The adversary's resources, the budgets and the counting modes should be handled along the same
  lines as in the classical game. The quantum case may need further kinds of budget (depth and
  width, for instance) and its own choice of which are counted.
- The budgets should be checked inside the game, which returns the resources that were used.

A notion for quantum adversaries also has to settle some points that have no classical
counterpart. In addition to the points of §3, it should make clear:

- How the adversary queries the idealized primitive in superposition (for example by XOR into a
  response register), in which directions a permutation is offered, and whether the choice of
  port or direction is classical or in superposition. Where both choices are covered, they should
  be separate, named notions.
- Which measures of the adversary's work are parameters: depth (rounds of queries), width
  (queries per round) or the total number of queries. The docstring should say exactly what one
  unit of each is.

Since honest signers have no quantum computer, it suffices to let the adversary make classical
signing queries. A notion that also allows signing queries in superposition is stronger, which is
fine, but it is not needed. The definition's docstring should say which of the two it is.

Bits of security are where the quantum case has to depart. The classical definition assumes a
bound that is linear in the adversary's work, and for a quantum adversary the dependence on the
resources is likely not linear. A quantum statement should therefore give an explicit formula
rather than a number of bits: a function that maps the resources the adversary spent to an upper
bound on its success probability. If the formula only holds under assumptions, such as a bound on
the adversary's queries (from above or from below) or a threshold on the success probability,
these should be made explicit. The formula may then be interpreted as a number of bits of
security via an explanatory remark. If that remark is in `SECURITYMODEL.md`, the docstring of the
theorem should refer to it.

The docstring of a headline theorem should name the model (QROM or QRPM, §2) and the kind of
access, so that the theorem can be read without opening the definitions.

## 6. Checklist for a PR that adds or changes a notion

- [ ] `SECURITYMODEL.md` describes the notion and, for every aspect of §3, how it differs
      from the classical one.
- [ ] `StatementsCheck.lean` pins the new definitions.
- [ ] None of the past issues of §7 recurs.

## 7. Past issues

Concrete problems found in review, kept as examples of what the guidelines above are meant to
prevent. Add to this list; do not generalize from it.

- Proof-only definitions in `Model/` (§1): invariants that only the proofs needed, such as a
  syntactic bound on the adversary's queries, and win probabilities without budgets that no
  headline statement used.
- A file under `Proof/` that was named and titled as "the model", but was a second,
  proof-internal formulation of an oracle (§1). A reformulation used only by proofs, likely with
  a proof of equivalence to the actual model, should say so in its name and its docstring.
- A QROM notion that ran a second transcription of the scheme's algorithms over two fixed hash
  functions instead of `Spec.scheme` (§2). The adjustment was explained only by a docstring
  saying the text was the same; the lemmas relating the transcription to the specification were
  under `Proof/`, so the reader had to compare the two by hand.
- An additive constant in a bound that was explained neither in the theorem's docstring nor in
  `SECURITYMODEL.md` (§4).
