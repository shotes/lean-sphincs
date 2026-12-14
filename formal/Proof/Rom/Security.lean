module

public import Proof.LifetimesH30

@[expose] public section

/-!
# The two keys in the random-oracle model

In the game of `Proof/Rom/Game.lean`, an adversary that itself makes at most `q` hash calls, in a game of at
most `q + 2^70` hash calls in all (key generation, the signer and the final verification included), forges with
probability at most `(q + 902) / 2^159`, for each of the two keys (`SecurityBits`).
The constant 902 is the 900 hash calls of one verification and 2.
-/

namespace leanSphincs

/-- The standard users' key has 159 bits of security in the random-oracle model, at the adversary's own count. -/
theorem standardUsers_rom : SecurityBits standardUsersKey 159 902 :=
  LifetimesH30.kept20_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (@Security.verifierHashCalls_h30 standardUsersKey rfl rfl rfl rfl) (by decide)

/-- The automated users' key has 159 bits of security in the random-oracle model, at the adversary's own count. -/
theorem automatedUsers_rom : SecurityBits automatedUsersKey 159 902 :=
  LifetimesH30.kept30_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (@Security.verifierHashCalls_h30 automatedUsersKey rfl rfl rfl rfl) (by decide)

end leanSphincs
