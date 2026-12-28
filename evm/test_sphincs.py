"""Tests of the reference signer's input checks, its search bounds, and the vectors it shares with formal/Tests/Spec.lean:
`python3 -m unittest discover -s evm`."""
from contextlib import contextmanager
import os
import re
import unittest
from unittest.mock import patch

import sphincs


class SigningBoundaryTests(unittest.TestCase):
    def test_keygen_input_checks_precede_hashing(self):
        with patch.object(sphincs, "shake256", side_effect=AssertionError("unexpected hash")):
            for seed in (bytes(sphincs.SEED_LEN - 1), bytes(sphincs.SEED_LEN + 1)):
                with self.assertRaisesRegex(ValueError, "seed"):
                    sphincs.keygen(seed, sphincs.STANDARD)
            with self.assertRaisesRegex(ValueError, "profile"):
                sphincs.keygen(bytes(sphincs.SEED_LEN), sphincs.STANDARD + 1)

    def test_verify_input_checks_precede_hashing(self):
        # As in the specification, a key, a message or a signature of another length is refused before any hash.
        parts = (bytes(2 * sphincs.N), bytes(sphincs.MSG_LEN), bytes(sphincs.SIG))
        with (
            patch.object(sphincs, "keccak256", side_effect=AssertionError("unexpected hash")),
            patch.object(sphincs, "shake256", side_effect=AssertionError("unexpected hash")),
        ):
            for i, part in enumerate(parts):
                for wrong in (b"", part[:-1], part + b"\x00"):
                    with self.subTest(part=i, length=len(wrong)):
                        self.assertFalse(sphincs.verify(*parts[:i], wrong, *parts[i + 1:]))

    def test_wrong_message_length_returns_none(self):
        with patch.object(sphincs, "keccak256", side_effect=AssertionError("unexpected hash")):
            for size in (sphincs.MSG_LEN - 1, sphincs.MSG_LEN + 1):
                self.assertIsNone(sphincs.sign(None, bytes(size)))

    def test_verify_refuses_a_message_of_another_length(self):
        # Every step after the checks of the lengths accepts, as for a signature made with MSG_LEN set to the
        # length of m: only the check of that length can refuse it.
        pk, sig = bytes(2 * sphincs.N), bytes(sphincs.SIG)
        with (
            patch.object(sphincs, "digest", return_value=(0, [0] * sphincs.K)),
            patch.object(sphincs, "fors_pk_from_sig", return_value=bytes(sphincs.N)),
            patch.object(sphincs, "wots_pk_from_sig", return_value=bytes(sphincs.N)),
            patch.object(sphincs, "climb", return_value=pk[sphincs.N:]),
        ):
            self.assertTrue(sphincs.verify(pk, bytes(sphincs.MSG_LEN), sig))
            for size in (0, sphincs.MSG_LEN - 1, sphincs.MSG_LEN + 1):
                with self.subTest(size=size):
                    self.assertFalse(sphincs.verify(pk, bytes(size), sig))

    def test_wots_counter_first_last_and_exhaustion(self):
        q, r = divmod(sphincs.T, sphincs.W - 1)
        good = [sphincs.W - 1] * q + ([r] if r else []) + [0] * (sphincs.V - q - bool(r))
        bad = [0] * sphincs.V
        cases = (([good], 0), ([bad, bad, good], 2), ([bad, bad, bad], None))
        for digits, expected in cases:
            with self.subTest(expected=expected):
                with (
                    patch.object(sphincs, "ATTEMPTS", 3),
                    patch.object(sphincs, "digits", side_effect=digits) as seen,
                    patch.object(sphincs, "wots_secrets", return_value=[bytes(sphincs.N)] * sphincs.V) as secrets,
                    patch.object(sphincs, "chain", return_value=bytes(sphincs.N)),
                ):
                    result = sphincs.wots_sign(b"", b"", 0, 0, 0, b"")
                self.assertEqual([ct.args[-1] for ct in seen.call_args_list],
                                 [i.to_bytes(4, "big") for i in range(len(digits))])
                if expected is None:
                    self.assertIsNone(result)
                    secrets.assert_not_called()
                else:
                    self.assertEqual(result, expected.to_bytes(4, "big") + bytes(sphincs.V * sphincs.N))

    def test_randomizer_wrap_and_last_attempt(self):
        max_randomizer = (1 << (8 * sphincs.N)) - 1
        outside_standard = 1 << (sum(sphincs.LAYERS[:2]) + sphincs.STANDARD)
        with (
            patch.object(sphincs, "ATTEMPTS", 2),
            patch.object(sphincs, "digest", side_effect=[(outside_standard, []), (0, [1])]) as seen,
        ):
            result = sphincs.randomizer(b"", b"", sphincs.STANDARD, b"", max_randomizer)
        self.assertEqual(result, (bytes(sphincs.N), 0, [1]))
        self.assertEqual([call.args[0] for call in seen.call_args_list],
                         [bytes([255]) * sphincs.N, bytes(sphincs.N)])

    def test_randomizer_first_attempt_for_automated_profile(self):
        last_index = (1 << sum(sphincs.LAYERS)) - 1
        with (
            patch.object(sphincs, "ATTEMPTS", 3),
            patch.object(sphincs, "digest", return_value=(last_index, [])) as seen,
        ):
            self.assertEqual(sphincs.randomizer(b"", b"", sphincs.AUTOMATED, b"", 0),
                             (bytes(sphincs.N), last_index, []))
        seen.assert_called_once()

    def test_randomizer_exhaustion_propagates_to_sign(self):
        key = (b"", b"", b"", b"", sphincs.STANDARD, [], [])
        outside_standard = 1 << (sum(sphincs.LAYERS[:2]) + sphincs.STANDARD)
        r0 = bytes(range(1, sphincs.N + 1))
        r1 = ((int.from_bytes(r0, "big") + 1) % (1 << (8 * sphincs.N))).to_bytes(sphincs.N, "big")
        with (
            patch.object(sphincs, "ATTEMPTS", 2),
            patch.object(sphincs, "keccak256", return_value=r0 + bytes(32 - sphincs.N)),
            patch.object(sphincs, "digest", return_value=(outside_standard, [])) as seen,
            patch.object(sphincs, "fors_sign", side_effect=AssertionError("unexpected FORS signing")),
        ):
            self.assertIsNone(sphincs.sign(key, bytes(sphincs.MSG_LEN)))
        self.assertEqual([call.args[0] for call in seen.call_args_list], [r0, r1])

    def test_wots_exhaustion_propagates_at_each_layer(self):
        key = (b"", b"", b"", b"", sphincs.STANDARD, [], [])
        value = bytes(sphincs.N)
        levels = [[value, value]] * sphincs.LAYERS[0] + [[value]]
        for layer in range(len(sphincs.LAYERS)):
            with self.subTest(layer=layer):
                with (
                    patch.object(sphincs, "keccak256", return_value=bytes(32)),
                    patch.object(sphincs, "randomizer", return_value=(value, 0, [])),
                    patch.object(sphincs, "fors_sign", return_value=(value, b"fors")),
                    patch.object(sphincs, "wots_sign", side_effect=[b"wots"] * layer + [None]) as wots,
                    patch.object(sphincs, "wots_pk", return_value=value),
                    patch.object(sphincs, "merkle", return_value=levels),
                ):
                    self.assertIsNone(sphincs.sign(key, bytes(sphincs.MSG_LEN)))
                self.assertEqual(wots.call_count, layer + 1)

    @staticmethod
    @contextmanager
    def _compact_scheme():
        layers = (1, 1, 2)
        k, a, v, t = 2, 2, 4, 30
        sig_len = sphincs.N + k * (a + 1) * sphincs.N + sum(4 + v * sphincs.N + h * sphincs.N for h in layers)
        orig_digest = sphincs.digest

        def compact_digest(r, p, root, m):
            index, indices = orig_digest(r, p, root, m)
            return index & ((1 << sum(layers)) - 1), indices

        with patch.multiple(
            sphincs,
            LAYERS=layers,
            K=k,
            A=a,
            V=v,
            T=t,
            STANDARD=1,
            AUTOMATED=2,
            SIG=sig_len,
            digest=compact_digest,
        ):
            yield sig_len

    def test_unmocked_keygen_sign_verify_roundtrip(self):
        """Exercise real unmocked keygen/sign/verify serialization with compact tree parameters."""
        seed = bytes([9]) * sphincs.SEED_LEN
        msg = bytes(range(sphincs.MSG_LEN))
        with self._compact_scheme() as sig_len:
            for profile in (sphincs.STANDARD, sphincs.AUTOMATED):
                with self.subTest(profile=profile):
                    pk, sk = sphincs.keygen(seed, profile)
                    self.assertEqual(len(pk), 2 * sphincs.N)
                    sig = sphincs.sign(sk, msg)
                    self.assertIsNotNone(sig)
                    self.assertEqual(len(sig), sig_len)
                    self.assertEqual(sphincs.sign(sk, msg), sig)
                    self.assertTrue(sphincs.verify(pk, msg, sig))
                    self.assertFalse(sphincs.verify(pk, msg[::-1], sig))
                    self.assertFalse(sphincs.verify(pk, msg, sig[:-1] + bytes([sig[-1] ^ 1])))

    def test_sign_takes_first_randomizer(self):
        """sign() tries R0 first and returns a signature starting with R0 when R0 lands."""
        P, prf, root = bytes([1]) * sphincs.N, bytes([2]) * 32, bytes([3]) * sphincs.N
        msg = bytes(range(sphincs.MSG_LEN))
        expected_r0 = sphincs.keccak256(prf + P + sphincs.FRAME + msg)[:sphincs.N]
        value = bytes(sphincs.N)
        levels = [[value, value]] * sphincs.LAYERS[0] + [[value]]
        kept = [[value, value]] * sphincs.STANDARD + [[value]]
        surrogates = [value] * (sphincs.LAYERS[2] - sphincs.STANDARD)
        key = (bytes(sphincs.SEED_LEN), P, prf, root, sphincs.STANDARD, kept, surrogates)
        with (
            patch.object(sphincs, "digest", return_value=(0, [])) as seen,
            patch.object(sphincs, "fors_sign", return_value=(value, b"fors")),
            patch.object(sphincs, "wots_sign", return_value=b"wots"),
            patch.object(sphincs, "wots_pk", return_value=value),
            patch.object(sphincs, "merkle", return_value=levels),
        ):
            sig = sphincs.sign(key, msg)
        self.assertIsNotNone(sig)
        self.assertEqual([call.args[0] for call in seen.call_args_list], [expected_r0])
        self.assertEqual(sig[:sphincs.N], expected_r0)

        with self._compact_scheme() as sig_len:
            pk, sk = sphincs.keygen(bytes([9]) * sphincs.SEED_LEN, sphincs.STANDARD)
            _, P, prf, root, b, _, _ = sk
            j = 0
            while True:
                m_first = b"first" + bytes(sphincs.MSG_LEN - 9) + j.to_bytes(4, "big")
                r0 = sphincs.keccak256(prf + P + sphincs.FRAME + m_first)[:sphincs.N]
                if sphincs.position(sphincs.digest(r0, P, root, m_first)[0], 2)[1] < 2**b:
                    break
                j += 1
            sig = sphincs.sign(sk, m_first)
            self.assertIsNotNone(sig)
            self.assertEqual(len(sig), sig_len)
            self.assertEqual(sig[:sphincs.N], r0)
            self.assertTrue(sphincs.verify(pk, m_first, sig))


class SpecificationConstantTests(unittest.TestCase):
    def test_constants_are_those_of_the_specification(self):
        # Each constant that sphincs.py shares with formal/Scheme/Spec.lean, read from its def there.
        # No other test reads ATTEMPTS at its value: the tests of the searches patch it.
        spec = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "formal", "Scheme",
                                 "Spec.lean"), encoding="utf-8").read()
        numbers = {name: int(base) ** int(power or 1)
                   for name, base, power in re.findall(r"^def (\w+) : ℕ := (\d+)(?: \^ (\d+))?$", spec, re.M)}
        names = ["N", "K", "A", "V", "W", "T", "MSG_LEN", "ATTEMPTS", "CHAIN", "WOTS_PK", "TREE", "FORS_TREE",
                 "FORS_ROOTS", "WOTS_PRF", "FORS_PRF", "ENCODING", "SURROGATE", "KEYS"]
        for name in names:
            with self.subTest(name=name):
                self.assertEqual(getattr(sphincs, name), numbers[name])
        layers = re.search(r"^def LAYERS : List ℕ := \[([\d, ]+)\]$", spec, re.M).group(1)
        self.assertEqual(sphincs.LAYERS, tuple(int(h) for h in layers.split(",")))
        profiles = re.search(r"^def Profile\.b : Profile → ℕ\n"
                             r"  \| \.standard => (\d+)\n  \| \.automated => (\d+)$", spec, re.M)
        self.assertEqual((sphincs.STANDARD, sphincs.AUTOMATED), tuple(int(b) for b in profiles.groups()))


class SpecificationVectorTests(unittest.TestCase):
    """keygen() and sign() against the parts of key generation and signing that formal/Tests/Spec.lean evaluates
    with `Spec` on the seed 80 81 … 9f and the message a0 a1 … c7, read from that file. No #guard evaluates
    `Spec.keygen` or `Spec.sign` whole (it takes over half an hour in Lean), nor does this test run keygen() whole
    (the 2^10 kept leaves take minutes here): it holds the steps of both to the values `Spec` gives there."""

    @classmethod
    def setUpClass(cls):
        spec = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "formal", "Tests",
                                 "Spec.lean"), encoding="utf-8").read()
        cls.hex = {name: bytes.fromhex(h) for name, h in re.findall(r'^def (\w+) : Bytes := hex "([0-9a-f]*)"$', spec, re.M)}
        cls.surrogates = [bytes.fromhex(h) for h in re.findall(
            r'hex "([0-9a-f]*)"', re.search(r"^def surrogates : List Bytes := \[(.*?)\]$", spec, re.M | re.S).group(1))]
        cls.wots_pks = {int(j): bytes.fromhex(h) for j, h in re.findall(
            r'^#guard run \(wotsPk P seed 2 0 (\d+)\) = hex "([0-9a-f]*)"$', spec, re.M)}
        cls.seed = bytes(range(0x80, 0x80 + sphincs.SEED_LEN))
        cls.message = bytes(range(0xa0, 0xa0 + sphincs.MSG_LEN))

    def test_keygen_reaches_the_public_key(self):
        # The kept part of the top tree is replaced by its root at height 10; the rest of keygen() runs as is.
        kept = [[]] * sphincs.STANDARD + [[self.hex["keptRoot"]]]
        with (
            patch.object(sphincs, "wots_pk", return_value=bytes(sphincs.N)),
            patch.object(sphincs, "merkle", return_value=kept),
        ):
            pk, (_, P, prf, root, b, _, surrogates) = sphincs.keygen(self.seed, sphincs.STANDARD)
        self.assertEqual(pk, self.hex["publicKey"])
        self.assertEqual((P, prf, root, b), (self.hex["P"], self.hex["prf"], self.hex["root"], sphincs.STANDARD))
        self.assertEqual(len(self.surrogates), sphincs.LAYERS[2] - sphincs.STANDARD)
        self.assertEqual(surrogates, self.surrogates)

    def test_top_one_time_keys(self):
        self.assertEqual(sorted(self.wots_pks), [0, 2**sphincs.STANDARD - 1])
        for j, want in self.wots_pks.items():
            with self.subTest(leaf=j):
                self.assertEqual(sphincs.wots_pk(self.hex["P"], self.seed, 2, 0, j), want)

    def test_randomizer_of_the_signature(self):
        P, root, R0, R = self.hex["P"], self.hex["root"], self.hex["R0"], self.hex["R"]
        self.assertEqual(sphincs.keccak256(self.hex["prf"] + P + sphincs.FRAME + self.message)[:sphincs.N], R0)
        selected = sphincs.randomizer(P, root, sphincs.STANDARD, self.message, int.from_bytes(R0, "big"))
        self.assertEqual(selected[0], R)


if __name__ == "__main__":
    unittest.main()
