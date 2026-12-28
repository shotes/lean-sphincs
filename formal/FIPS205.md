# Departures from FIPS 205

leanSPHINCS is a variant of SLH-DSA, the stateless hash-based signature of
[FIPS 205](https://doi.org/10.6028/NIST.FIPS.205). This file lists where the scheme of `Scheme/Spec.lean` departs
from FIPS 205, so that a reader who knows the standard can see where its analysis stops applying. Section and
algorithm numbers are those of FIPS 205. `n` is the length of a hash value in bytes; for leanSPHINCS it is
`N = 20`.

## Departures

| # | FIPS 205 | leanSPHINCS |
|---|---|---|
| 1 | WOTS+ has `len₁ = 2n` chains for the digits of the message and `len₂ = 3` chains for a checksum (Section 5). | WOTS+C: 40 chains and no checksum. The signer searches for a 4-byte counter for which the 40 digits sum to `T = 375` (`wotsCounter`). |
| 2 | WOTS+ signs the `n`-byte value itself, as base-16 digits (Algorithm 7). | WOTS+C signs the first 160 bits of `Keccak-256(P ‖ ADRSc ‖ M ‖ counter)`, with the new address type `ENCODING` (`digits`). |
| 3 | A WOTS+ signature is `len · n` bytes (Section 5.2). | A WOTS+C signature is the 4-byte counter, then 40 values of 20 bytes. |
| 4 | `n` is 16, 24 or 32 (Table 2). The functions are SHAKE256 (Section 11.1) or SHA-256 and SHA-512 (Section 11.2). | `n = 20`. `F`, `H`, `T_l`, `H_msg` and `PRF_msg` are Keccak-256, and their outputs are truncated to 20 bytes except for the digest; `PRF` is SHAKE256. |
| 5 | The SHAKE parameter sets hash the 32-byte `ADRS`. The 22-byte compressed `ADRSc` is used only by the SHA2 parameter sets, after `PK.seed` and `64 − n` or `128 − n` zero bytes (Section 11.2). | The tweakable hash is `Keccak-256(P ‖ ADRSc ‖ x)`, with the 22-byte `ADRSc` and no padding (`th`). |
| 6 | Seven address types, 0 to 6 (Section 4.2). | Three more: `ENCODING = 7` for the WOTS+C digits, `SURROGATE = 8` for the surrogates of the pruned top tree, `KEYS = 9` for key generation. |
| 7 | `PRF` gives one `n`-byte secret per call, with the chain or leaf in the address (Algorithms 6, 14). | One SHAKE256 output gives all the secrets of a WOTS+C key (800 bytes) or of a FORS tree (20,480 bytes) (`secrets`). |
| 8 | `SK.seed`, `SK.prf` and `PK.seed` are three independent random values from an approved random bit generator (Section 3.1, Algorithm 21). | One 32-byte seed `S` is `SK.seed`. `P` (20 bytes) and `prf` (32 bytes) are derived from `S` and the profile by SHAKE256 (`keygen`). |
| 9 | `d` layers of trees of the same height `h′ = h / d` (Section 7). | Three layers of heights 5, 5 and 20, the bottom layer first (`LAYERS`). |
| 10 | Full Merkle trees. | The signer keeps the first `2^b` of the `2^20` leaves of the top tree (`b = 10` for `standard`, 20 for `automated`). Surrogates take the place of the rest, and the profile enters the public key (`Profile`, `keygen`). |
| 11 | `R = PRF_msg(SK.prf, opt_rand, M)`. The hedged variant, with fresh `opt_rand`, is the default; the deterministic variant sets `opt_rand = PK.seed` (Section 9.2). | Deterministic. The first randomizer is the first 20 bytes of `Keccak-256(prf ‖ P ‖ FRAME ‖ m)`. The signer then tries it, plus 1, plus 2, and so on (modulo `2^160`), until the leaf of the digest is a kept leaf of the top tree (`randomizer`). |
| 12 | Signing returns a signature, unless the context string is longer than 255 bytes or random bit generation fails (Algorithm 22). | `sign` returns no signature for a message that is not 40 bytes, or when the search for the randomizer or for one of the three WOTS+C counters reaches `2^32` attempts. |
| 13 | A message of any length, a context string of 0 to 255 bytes chosen by the application, and a pre-hash variant (Section 10.2). | A message of exactly 40 bytes, the fixed context `leanSPHINCS:160-v1`, framed as in pure signing, and no pre-hash variant. |
| 14 | Verification returns false for a signature of the wrong length or a context string that is too long (Algorithms 20, 24), and otherwise when the computed root differs from `PK.root`. | `verify` also returns false for a public key or a message of the wrong length, and when the digits of a WOTS+C signature do not sum to `T`. |
| 15 | A key pair of a parameter set of Table 2 may sign up to `2^64` messages (Section 11). | The security theorems hold up to 130,687 (`standard`) or 33,981,680 (`automated`) signing requests per key. The application must enforce the limit; the reference signer does not. |

## What follows FIPS 205

Apart from the hash functions and the parameters, these parts follow FIPS 205: the input order of `H_msg`
(`R ‖ PK.seed ‖ PK.root ‖ M`) and of `PRF` (`PK.seed ‖ ADRS ‖ SK.seed`), the framing of a message under a context
(`0x00 ‖ len(ctx) ‖ ctx ‖ M`, Algorithm 22), the split of the digest into the FORS indices, the tree and the leaf
(Algorithm 19), the order of the FORS indices, the FORS trees and signature (Section 8) apart from the derivation
of the secrets, the address types 0 to 4 and the use of their words, and the layout of a signature (`R`, then the
FORS signature, then one signature for each layer, the bottom layer first).

## Sources

The pruning of the top tree follows Conduition's
[hypertree pruning](https://github.com/conduition/hypertree-pruning-paper). WOTS+C is from Hülsing, Kudinov, Ronen
and Yogev, [*SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost*](https://eprint.iacr.org/2022/778), IEEE S&P
2023. The rationale for the other departures is not yet written down.
