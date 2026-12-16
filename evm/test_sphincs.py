"""Tests of the reference signer's input checks and search bounds: `python3 -m unittest discover -s evm`."""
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

    def test_wrong_message_length_returns_none(self):
        with patch.object(sphincs, "keccak256", side_effect=AssertionError("unexpected hash")):
            for size in (sphincs.MSG_LEN - 1, sphincs.MSG_LEN + 1):
                self.assertIsNone(sphincs.sign(None, bytes(size)))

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

    def test_unmocked_keygen_sign_verify_roundtrip(self):
        """Exercise real unmocked keygen/sign/verify serialization with compact tree parameters."""
        layers = (1, 1, 2)
        k, a, v, t = 2, 2, 4, 30
        sig_len = sphincs.N + k * (a + 1) * sphincs.N + sum(4 + v * sphincs.N + h * sphincs.N for h in layers)
        seed = bytes([9]) * sphincs.SEED_LEN
        msg = bytes(range(sphincs.MSG_LEN))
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


if __name__ == "__main__":
    unittest.main()
