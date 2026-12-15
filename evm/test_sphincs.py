"""Tests of the reference signer's input checks and search bounds: `python3 -m unittest discover -s evm`."""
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

    def test_keygen_reads_b_not_the_names_of_the_profiles(self):
        # No test makes a key of the automated profile, which takes hours: make one of height 2 under each name.
        seed, b = bytes(range(sphincs.SEED_LEN)), 2
        leaf = lambda P, S, layer, tree, j: j.to_bytes(sphincs.N, "big")
        keys = []
        for standard, automated in ((b, b + 1), (b - 1, b), (b + 1, b)):
            with (
                patch.object(sphincs, "STANDARD", standard),
                patch.object(sphincs, "AUTOMATED", automated),
                patch.object(sphincs, "wots_pk", side_effect=leaf),
            ):
                keys.append(sphincs.keygen(seed, b))
        self.assertEqual(keys[1], keys[0])
        self.assertEqual(keys[2], keys[0])
        kept = keys[0][1][5]
        self.assertEqual([len(level) for level in kept], [2**(b - z) for z in range(b + 1)])

    def test_randomizer_exhaustion_propagates_to_sign(self):
        key = (b"", b"", b"", b"", sphincs.STANDARD, [], [])
        outside_standard = 1 << (sum(sphincs.LAYERS[:2]) + sphincs.STANDARD)
        with (
            patch.object(sphincs, "ATTEMPTS", 2),
            patch.object(sphincs, "keccak256", return_value=bytes(32)),
            patch.object(sphincs, "digest", return_value=(outside_standard, [])) as seen,
            patch.object(sphincs, "fors_sign", side_effect=AssertionError("unexpected FORS signing")),
        ):
            self.assertIsNone(sphincs.sign(key, bytes(sphincs.MSG_LEN)))
        self.assertEqual(seen.call_count, 2)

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


if __name__ == "__main__":
    unittest.main()
