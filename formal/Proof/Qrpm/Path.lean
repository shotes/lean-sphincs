module

public import Proof.Qrpm.Plan
public import Proof.Quantum.Layout.Block

@[expose] public section

/-!
# The sponge paths of the keyed SHAKE and PRF calls

Over a fixed permutation `π`, SHAKE256 and Keccak-256 are read off the absorbed state
(`absorbed`): Keccak-256 is its first 32 rate bytes (`keccak_run`), SHAKE256 read to `L` bytes is the
first `L` bytes of the rates of its first `⌊(L - 1) / 136⌋ + 1` iterates under `π` (`shake_run`).
Absorbing a one-block input calls `π` once at its first input (`absorbed_of_lt`); longer inputs
continue from that output (`absorbed_of_le`).

When the edges `v` fit their sources (`Fits`), the scheme's calls read exactly the visible material:
the KEYS call gives `P ‖ k` (`shake_keys`), a slot call read to `n ≤ 20480` bytes gives the first `n`
bytes of the slot's stream (`shake_slots`), and the PRF gives the request's base (`prf_at`). The
edges are determined by `π` (`shake_unique`, `prf_unique`).
-/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private Keccak

/-! ## Laws of the two sponges over a fixed permutation -/

section Laws

variable (π : Equiv.Perm KeccakState)

/-- The state after absorbing `data` with first padding byte `first` from the zero state. -/
def absorbed (first : UInt8) (data : List UInt8) : KeccakState :=
  Id.run (absorbWith (fun x ↦ (pure (π x) : Id KeccakState)) first (data.length / rate)
    (Vector.replicate 25 0) data)

/-- A one-block input: absorbing calls `π` once, at the first input. -/
theorem absorbed_of_lt (first : UInt8) {data : List UInt8} (h : data.length < 136) :
    absorbed π first data = π (Quantum.Layout.firstInput first data) := by
  rw [absorbed, Quantum.Layout.absorbWith_zero]
  simp only [h, ↓reduceIte]
  rfl

/-- An input of 136 bytes or more: absorbing continues from `π` at the first input. -/
theorem absorbed_of_le (first : UInt8) {data : List UInt8} (h : 136 ≤ data.length) :
    absorbed π first data =
      Id.run (absorbWith (fun x ↦ (pure (π x) : Id KeccakState)) first (data.length / 136 - 1)
        (π (Quantum.Layout.firstInput first data)) (data.drop 136)) := by
  rw [absorbed, Quantum.Layout.absorbWith_zero]
  simp only [show ¬ data.length < 136 by omega, ↓reduceIte]
  rfl

/-- Squeezing reads the rates of the iterates of `π`. -/
theorem squeeze_run (more : ℕ) (s : KeccakState) :
    Id.run (squeezeWith (fun x ↦ (pure (π x) : Id KeccakState)) more s) =
      (List.range (more + 1)).map fun j ↦ rateBytes ((⇑π)^[j] s) := by
  induction more generalizing s with
  | zero => rfl
  | succ more ih =>
    change rateBytes s :: Id.run (squeezeWith (fun x ↦ (pure (π x) : Id KeccakState)) more (π s)) = _
    rw [ih, List.range_succ_eq_map (n := more + 1), List.map_cons, List.map_map]
    rfl

theorem toList_ofFn_getD (l : List UInt8) {L : ℕ} (h : L ≤ l.length) :
    (Vector.ofFn fun j : Fin L ↦ l.getD j.val 0).toList = l.take L := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 ↦ ?_
  simp only [Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- SHAKE256 read to `L` bytes, for every input and output length: the first `L` bytes of the rates
of the first `⌊(L - 1) / 136⌋ + 1` iterates of the absorbed state. -/
theorem shake_run (data : Bytes) (L : ℕ) :
    ((hashesOf π).shake256 data L).run =
      (((List.range ((L - 1) / 136 + 1)).map fun j ↦
        rateBytes ((⇑π)^[j] (absorbed π shakePadFirst data))).flatMap Vector.toList).take L := by
  change (Vector.ofFn fun j : Fin L ↦ ((Id.run (squeezeWith (fun x ↦ (pure (π x) : Id KeccakState))
    ((L - 1) / 136) (absorbed π shakePadFirst data))).flatMap Vector.toList).getD j.val 0).toList = _
  rw [squeeze_run, toList_ofFn_getD]
  rw [length_rates, List.length_map, List.length_range]
  omega

/-- Keccak-256, for every input length: the first 32 rate bytes of the absorbed state. -/
theorem keccak_run (data : Bytes) :
    ((hashesOf π).keccak256 data).run = (rateBytes (absorbed π padFirst data)).toList.take 32 := by
  change Keccak.digestBytes #v[lane (absorbed π padFirst data) 0, lane (absorbed π padFirst data) 1,
    lane (absorbed π padFirst data) 2, lane (absorbed π padFirst data) 3] = _
  rw [Lanes.digestLanes_eq]
  change (Lanes.Digest256.ofRpm _).toBytes.toList = _
  rw [Lanes.toBytes_ofRpm]
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp [Transfer.RateBytes.digest]

/-- The first `n` bytes of the rates of `a` iterates do not depend on further iterates. -/
theorem take_rates {f : ℕ → Rate} {a b n : ℕ} (hab : a ≤ b) (hn : n ≤ a * 136) :
    (((List.range a).map f).flatMap Vector.toList).take n =
      (((List.range b).map f).flatMap Vector.toList).take n := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [List.range_add, List.map_append, List.flatMap_append, List.take_append_of_le_length]
  rwa [length_rates, List.length_map, List.length_range]

end Laws

/-! ## The SHAKE edges -/

section Shake

variable {p : Profile} {s : Seed} {v : Edge → KeccakState} {π : Equiv.Perm KeccakState}

theorem fits_none (h : Fits (shakeSource p s v) v π) : π (firstShake (keyInput p s)) = v none :=
  h none

theorem fits_zero (h : Fits (shakeSource p s v) v π) (i : Slot) :
    π (firstShake (slotInput (visibleP v) s i)) = v (some (i, 0)) := by
  simpa [shakeSource] using h (some (i, 0))

theorem fits_succ (h : Fits (shakeSource p s v) v π) (i : Slot) {j : ℕ} (hj : j + 1 < 151) :
    π (v (some (i, ⟨j, by omega⟩))) = v (some (i, ⟨j + 1, hj⟩)) := by
  simpa [shakeSource] using h (some (i, ⟨j + 1, hj⟩))

/-- Along a slot, the edges are the iterates of `π` from its first output. -/
theorem fits_iterate (h : Fits (shakeSource p s v) v π) (i : Slot) :
    ∀ (j : ℕ) (hj : j < 151), (⇑π)^[j] (v (some (i, 0))) = v (some (i, ⟨j, hj⟩))
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', fits_iterate h i j (by omega), fits_succ h i hj]

end Shake

/-- The edges of the SHAKE calls are determined by `π`: the KEYS edge fixes `P`, then each slot's
first input and its squeezing chain. -/
theorem shake_unique (p : Profile) (s : Seed) : UniqueFit (shakeSource p s) := by
  intro v w π hv hw
  have hn : v none = w none := by rw [← fits_none hv, ← fits_none hw]
  have hP : visibleP v = visibleP w := by rw [visibleP, visibleP, hn]
  funext e
  rcases e with _ | ⟨i, j, hj⟩
  · exact hn
  · rw [← fits_iterate hv i j hj, ← fits_iterate hw i j hj, ← fits_zero hv, ← fits_zero hw, hP]

/-- The KEYS call reads `P ‖ k` from the KEYS edge. -/
theorem shake_keys (p : Profile) (s : Seed) (v : Edge → KeccakState) (π : Equiv.Perm KeccakState)
    (h : Fits (shakeSource p s v) v π) :
    ((hashesOf π).shake256 (keyInput p s) (N + 32)).run =
      (visibleP v).toList ++ (visibleK v).toList := by
  rw [shake_run, absorbed_of_lt π _ (by rw [length_keyInput]; omega)]
  change ((rateBytes (π (firstShake (keyInput p s)))).toList ++ []).take 52 = _
  rw [fits_none h, List.append_nil, visibleP, visibleK, keyP, keyK, takeWord, splitVec_fst,
    splitVec_fst, splitVec_snd, show (52 : ℕ) = 20 + 32 from rfl, List.take_add]

/-- A slot call read to `n ≤ 20480` bytes reads the first `n` bytes of the slot's stream. -/
theorem shake_slots (p : Profile) (s : Seed) (v : Edge → KeccakState) (π : Equiv.Perm KeccakState)
    (h : Fits (shakeSource p s v) v π) (i : Slot) (n : ℕ) (hn : n ≤ 20480) :
    ((hashesOf π).shake256 (slotInput (visibleP v) s i) n).run = (visibleT v i).toList.take n := by
  rw [shake_run, absorbed_of_lt π _ (by rw [length_slotInput]; omega)]
  change (((List.range ((n - 1) / 136 + 1)).map fun j ↦
    rateBytes ((⇑π)^[j] (π (firstShake (slotInput (visibleP v) s i))))).flatMap Vector.toList).take n = _
  have hT : (visibleT v i).toList =
      ((List.ofFn fun j : Fin 151 ↦ rateBytes (v (some (i, j)))).flatMap Vector.toList).take 20480 :=
    vec_toList _ (by rw [List.length_take, length_rates, List.length_ofFn]; rfl)
  have e : (List.ofFn fun j : Fin 151 ↦ rateBytes (v (some (i, j)))) =
      (List.range 151).map fun j ↦ rateBytes ((⇑π)^[j] (v (some (i, 0)))) := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
      fun j h1 h2 ↦ ?_
    rw [List.length_ofFn] at h1
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, fits_iterate h i j h1]
  rw [fits_zero h, take_rates (b := 151) (by omega) (by omega), hT, List.take_take,
    Nat.min_eq_left hn, e]

/-! ## The PRF edges -/

/-- The edges of the PRF calls are their outputs under `π`. -/
theorem prf_unique (P : Word) (k : Seed) : UniqueFit (prfSource P k) := by
  intro v w π hv hw
  funext m
  rw [← hv m, ← hw m]
  rfl

/-- The PRF reads the request's base from its edge. -/
theorem prf_at (P : Word) (k : Seed) (v : Req → KeccakState) (π : Equiv.Perm KeccakState)
    (h : Fits (prfSource P k v) v π) (m : Req) :
    ((hashesOf π).keccak256 (prfInput P k m)).run.take N = (visibleR v m).toList := by
  rw [keccak_run, absorbed_of_lt π _ (by rw [length_prfInput]; omega)]
  change ((rateBytes (π (firstPrf P k m))).toList.take 32).take 20 = _
  rw [show π (firstPrf P k m) = v m from h m, List.take_take, visibleR, takeWord, splitVec_fst]
  rfl

end leanSphincs.QuantumGame.Qrpm
