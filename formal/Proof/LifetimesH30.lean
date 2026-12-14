module

public import Proof.Own.Closing
public import Proof.Certificates.H30

@[expose] public section

/-! Proofs of the lifetimes at 159 bits of the key of height 30, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 902) / 2^159`, where 902 is the
900 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every
`Params` with the key's fields and applies the unified Monotone-Poissonization + Cell-Thinning + Bellman
closing theorem of `Own/Closing.lean` to the certificates of `Certificates/H30.lean`. -/

namespace leanSphincs.LifetimesH30

open Security ForsPotential

/-- Every instance kept, 33,981,680 signatures. -/
theorem kept30_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 30) (hb : subtreeHeight = 30) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 900) (hN : signatureLimit = 33981680) :
    SecurityBits P 159 902 := by
  have h := @det_bitsUnifiedFull P hb0 160 40 30 30 17 10 33981680 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h30_b30 Unified.cert_h30_b30_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^20 leaves of the top layer), 130,687 signatures. -/
theorem kept20_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 30) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 900) (hN : signatureLimit = 130687) :
    SecurityBits P 159 902 := by
  have h := @det_bitsUnified P hb0 160 40 30 20 17 10 130687 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h30_b20 Unified.cert_h30_b20_ok [] [H0.coverh_h30_b20_0] H0.covers_h30_b20_ok
  rwa [hV] at h

end leanSphincs.LifetimesH30
