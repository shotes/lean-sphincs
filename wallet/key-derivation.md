# leanSPHINCS: key derivation from a BIP-39 recovery phrase

This document is not part of the scheme, of its Lean model or of the audit's scope. It says how a wallet
obtains the scheme's 32-byte key-generation seed, the `S` of `keygen`, from a BIP-39 recovery phrase, so that
one phrase gives the same key in every wallet. The scheme is leanSPHINCS, as this repository defines it.

The derivation uses HMAC-SHA512 only. It is SLIP-0010's derivation with every step hardened, as section 1
defines it, and with one change: the master key string is `leanSPHINCS seed`. No step involves an elliptic
curve.

## 1. Derivation

`‖` is concatenation, `ser32(i)` is SLIP-0010's: the integer i as 4 bytes, most significant first, and
`x[a..b)` is the bytes a to b - 1 of x.

```
B      = the BIP-39 seed of the phrase and its passphrase, 64 bytes
         (PBKDF2-HMAC-SHA512, 2048 iterations, exactly as BIP-39 specifies; no passphrase = the empty string)
root   I = HMAC-SHA512(key = "leanSPHINCS seed", data = B)
       k = I[0..32),  c = I[32..64)
child  for each index i of the path, in order:
       I = HMAC-SHA512(key = c, data = 0x00 ‖ k ‖ ser32(2^31 + i))         37 bytes of data
       k = I[0..32),  c = I[32..64)
S      = k after the last index, taken as is; the last c is discarded
path   m / 44' / 1272979177' / account' / 0' / index'
key    (public key, secret key) = keygen(S, profile)                       formal/Scheme/Spec.lean, evm/sphincs.py
```

The key of the root is the 16 ASCII bytes `6c 65 61 6e 53 50 48 49 4e 43 53 20 73 65 65 64`, without a
terminator.

Every step is **hardened**: a child is computed from its parent's secret. The HMAC is keyed with the parent's
chain code c, and its data holds the parent's key k and an index of 2^31 or more. Without the parent's k and
c nobody can compute a child, and from a child nobody can find its parent or its siblings short of inverting
HMAC-SHA512. BIP-32 and SLIP-0010 also have a step that is not hardened, in which a child
is computed from the parent's public key. It needs a key with a public point on an elliptic curve. A node of
this tree has none, so that step does not exist here.

The child key is the left half of the HMAC output, taken as is. This is SLIP-0010's rule where a key is a
byte string and not a number modulo the order of a curve: it "uses the produced hashes directly as private
keys". Every 32-byte k is valid: nothing is tested, reduced or retried.

## 2. The path

| Level   | Value        | Meaning                                                                                 |
| ------- | ------------ | --------------------------------------------------------------------------------------- |
| purpose | 44           | the five-level shape of BIP-44, here with every level hardened                          |
| scheme  | 1272979177   | the CRC-32 (as in zlib) of the ASCII string `leanSPHINCS`, `0x4BE01EE9`                 |
| account | 0, 1, 2, ... | the user's account                                                                      |
| fixed   | 0            | always 0                                                                                |
| index   | 0, 1, 2, ... | the number of the key in its account: 0 first, the next number when the key is replaced |

1272979177 was not a coin type of SLIP-0044 on 2026-12-15. For account 0 and index 0 the five path words are
`8000002C CBE01EE9 80000000 80000000 80000000`.

## 3. Rules

1. Every level is hardened, and the path has exactly these five levels, with the fourth always 0 and with
   account and index below 2^31. An implementation MUST refuse any other path.
2. This master key string and this path are for leanSPHINCS and for nothing else. Another scheme MUST take a
   master key string and a scheme number of its own.
3. B and every k and c are as secret as the key. They MUST NOT leave the wallet, and MUST NOT be used as the
   key of any other scheme: no elliptic-curve public key is ever computed from a node of this tree.
4. The profile (10 or 20) is an input of key generation, not of the path: one S has a different public key
   for each profile.
5. The recovery phrase MUST have 24 words, which is 256 bits of entropy. A shorter phrase caps every derived
   key, and every later use of the phrase, at its own entropy: 128 bits for 12 words. A wallet that sees the
   phrase MUST refuse to derive from one of another length. Software that cannot see the phrase, such as an
   app on a hardware wallet whose operating system holds it, cannot check the length: its documentation MUST
   state this requirement.
6. A phrase restores a key, not the count of its signing requests, which the application must keep under the
   key's limit (130,687 or 33,981,680, by profile). After a restore, the count of the key in use, of index n,
   is unknown: with its next signature the wallet moves to the key of index n + 1. A wallet also moves to the
   next index when a key reaches its limit. How an account accepts the new key is the account's matter.
   Devices that use one key draw on one limit. The signer is deterministic (`sign` in `formal/Scheme/Spec.lean`
   starts its randomizer search from the secret key and the message), so two devices give the same signature
   for the same message, but each new message is a new request: k devices that each count to the limit make up
   to k times the limit of requests for that key (`formal/SECURITYMODEL.md` says what is known past the limit).
   Two devices restored from one phrase that both move to the key of index n + 1 share that key with a counter
   each. This document does not say how a restored device learns n, how devices that share a key coordinate
   their count, or how an account learns and authorises the key of the next index.
7. An implementation MAY refuse a k of 32 zero bytes, as the sign of a derivation that did not run.

## 4. Hardware wallets

On some hardware wallets the operating system derives and the app never sees B. The app asks for this
hardened derivation at the path above, with `leanSPHINCS seed` as the master key string, and receives S. Such
a system limits an app to the path prefixes it has declared, here `44'/1272979177'`, and does not look at the
string: the prefix is what keeps other apps away from this key. Not yet confirmed on a device: that the
operating system honours a master key string of the app's own.

## 5. Why

- **Hash functions only.** A node is 32 secret bytes and a chain code. No node has an elliptic-curve public
  key, so no value exists that a quantum computer could turn into a node. In BIP-32, by contrast, a quantum
  computer turns the exported extended public key of any ancestor into every key below it, hardened or not.
- **Independent of the phrase's other keys.** The BIP-32 tree starts from HMAC-SHA512 under `Bitcoin seed`,
  this one under `leanSPHINCS seed`. Knowing every key of one tree, its root included, gives neither B nor
  the other tree: HMAC-SHA512 would have to be inverted.
- **A path of its own.** `1272979177` comes from the scheme's name and is no registered coin type, so the
  prefix that a hardware-wallet app declares for it is not the prefix of another coin's app.
- **Outside the Lean model.** The theorems take a uniform seed for each key. A derived seed is uniform only
  as far as HMAC-SHA512 behaves as a random function and the phrase has the entropy of rule 5.

## 6. Test vectors

```
mnemonic     abandon (23 times) art
path         m/44'/1272979177'/0'/0'/0'       profile 10

1. no passphrase
   B           408b285c123836004f4b8842c89324c1f01382450c0d439af345ba7fc49acf70
               5489c6fc77dbd4e3dc1dd8cc6bc9f043db8ada1e243c4a0eafb290d399480840
   root k      cee7c02f5bdd4a5f03c93b17fdaa082711675caeacedf9cc602d062caa81aec8
   root c      52e65ac205e56972687a683a2c44104217f87ca8bd1314c98453bdfdf07782e7
   k, 44'      8dad7a730b610b01345a880a680dd8091dad9a5c6818d28a41d66afbe66c6c40
   k, scheme   b1a10d89e664baa2b1be25a60f244999301ead2fdee9006e38956551da5f57d1
   k, account  80669c3442812c0224da4cd506e5f896e6f1a704f04cdf3841704810bbba3ed7
   k, fixed    8b938bf88f72f20d4e20548512a89479b26804022a6b87b3758cce39bbb694db
   S           ad9076460962590fbd4e39a37898910797be2eec6f54bbb63e0e3ade003e9b31
   public key  356e036346283a7a775fce6000660fae57caa28a0eb83c7389e31ed651ff0bd4dd4e9227bbd63004
   S of account 1, index 0           d3ff20db0ed8319c0eaa183ec5169744c8424efc875833f4313415ff9cc830cc
   S of account 0, index 1           24d62e53ffc5d114eb1e59cba841cb93432db4b6ba1bb31b0074367e138dd54f

2. passphrase TREZOR
   B           bda85446c68413707090a52022edd26a1c9462295029f2e60cd7c4f2bbd30971
               70af7a4d73245cafa9c3cca8d561a7c3de6f5d4a10be8ed2a5e608d68f92fcc8
   S           96ebd446be37f3131aad58b8ff136d0b759ad3cbc4bb4b21b0ab5d066c9545e7
   public key  fc15fd66a70e21d9b8e39de3ac44c4dd662e558f8aa9fa0e1fcdd887b9318c87c8feee58c6a721ab

3. another phrase (glory promote mansion idle axis finger extra february uncover one trip resource lawn
   turtle enact monster seven myth punch hobby comfort wild raise skin), no passphrase
   S           5a7ecca605dd48c236fd92467a693b12faa2914f8a649392cedd7db27b0306a5
   public key  f8f51be54fa2eab46034bf639d5b12eadd84394fc79d24ef176c7b29e2e50fc6e55bfd2986f9dcd1
```

`python3 wallet/key_derivation.py --check` recomputes every value above, the public keys by `evm/sphincs.py`.
