module

public import Proof.MultiUser.Reduction.LazyPotential

@[expose] public section

/-!
# Collisions with signed encodings in the game with the lazy table

The potential `encPot pk known base` of `Reduction/EncPotential.lean` bounds the event `EncColl`
(`indicator_encColl_le`). Here it is carried through the game with the lazy table:

* the search of the counter of a key in the tail of a signature is the search `searchProg` of
  `Reduction/EncSearch.lean` (`revealSearch_eq_searchProg`);
* the base randomizer, the calls of the message digest and the rest of the tail after the searches
  reveal no encoding and leave the random oracle at the encodings, so they leave the potential
  (`encPot_of_mem_revealWalk`, `encPot_of_mem_lazyHash_digest`, `encLo_of_mem_revealTail`);
* hence a tail and a signature do not raise the potential in expectation, from a state where every
  key with a revealed encoding is searched (`expectedValue_encPot_revealTail_le`,
  `expectedValue_encPot_signVia_le`);
* a hash call raises it by at most `sharing pk / 2^160` (`expectedValue_encPot_lazyHash_le`, whose
  hypothesis on the searches is `KInv.searched_of_ins`).

So `EncColl` at the end of the game has probability at most the potential at the start and
`sharing pk / 2^160` per hash call of the adversary and of the verification
(`expectedValue_encColl_le`); after the reveal of the public keys the potential is zero
(`expectedValue_encColl_le_start`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ} {pk : Fin N → PublicKey}

/-! ## The search of a counter -/

/-- The search of the counter of a key in the tail is the search of `Reduction/EncSearch.lean`. -/
theorem revealSearch_eq_searchProg (u : Fin N) (key : KeyAt) :
    ∀ attempts counter : ℕ, revealSearch u key attempts counter = searchProg u key attempts counter
  | 0, _ => rfl
  | attempts + 1, counter => by
    rw [revealSearch, searchProg, revealSearch_eq_searchProg u key attempts (counter + 1)]
    rfl

/-- Being searched for all keys depends on the revealed encodings only. -/
theorem EncOrdered.congr {known known' : ∀ c : Coord N, Option (Val c)} (h : EncOrdered known)
    (hk : ∀ u key c, encLo known' u key c = encLo known u key c) : EncOrdered known' := by
  intro u key c hc
  rw [hk] at hc
  exact (searched_congr (hk u key)).mpr (h u key c hc)

/-! ## The tail of a signature -/

/-- **The rest of a tail reveals no encoding**: after the searches, the rest of the tail leaves
the revealed encodings and the random oracle. -/
theorem encLo_of_mem_revealTail {u : Fin N} {index : Index} {sel : Sel} {z : SimState N}
    {z' : (Layer → Option (Counter × Encoding)) × SimState N} {w : Tail × SimState N}
    (hz' : z' ∈ support ((simulateQ (lazySim (builder N).graph) (sequenceFin fun lay : Layer =>
      revealSearch u (keyOn index lay) encodingAttemptLimit 0)).run z))
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z))
    (hle : KnownLE z'.2.2.known w.2.2.known) :
    (∀ u' key c, encLo w.2.2.known u' key c = encLo z'.2.2.known u' key c) ∧
      w.2.2.base = z'.2.2.base := by
  obtain ⟨T, hT⟩ := exists_knownT w.2.2.known
  have hT' : KnownT T z'.2.2.known := fun c v h => hT c v (hle c v h)
  have hTz : KnownT T z.2.known := fun c v h =>
    hT c v (knownLE_of_mem_simulateQ_lazySim _ _ hw c v h)
  have hst : w.2.2 = revealAllT T (tailCoords T u index sel) z.2 :=
    congrArg (fun a => a.2.2) (of_mem_lazy_revealTail hw hT)
  have hst' : z'.2.2 = revealAllT T (List.ofFn fun lay : Layer =>
      searchCoords T u (keyOn index lay) encodingAttemptLimit 0).flatten z.2 :=
    congrArg (fun a => a.2.2) ((lazyAsTable_sequenceFin _ fun lay =>
      lazyAsTable_revealSearch u (keyOn index lay) encodingAttemptLimit 0).eq_of_revealsT hz' hT'
        (RevealsT.sequenceFin _ fun lay =>
          revealsT_revealSearch u (keyOn index lay) encodingAttemptLimit 0))
  refine ⟨fun u' key c => ?_, by rw [hst, hst', revealAllT_base, revealAllT_base]⟩
  unfold encLo
  by_cases hmem : encC u' key c ∈ (List.ofFn fun lay : Layer =>
      searchCoords T u (keyOn index lay) encodingAttemptLimit 0).flatten
  · have h' : z'.2.2.known (encC u' key c) = some (T (encC u' key c)) := by
      rw [hst']
      exact revealAllT_known_of_mem hTz hmem
    rw [h', hle _ _ h']
  · have hnot : encC u' key c ∉ tailCoords T u index sel := fun h =>
      hmem (enc_mem_search_of_mem_tailCoords h)
    rw [hst, hst', revealAllT_known_of_not_mem T _ _ hnot, revealAllT_known_of_not_mem T _ _ hmem]

/-- **The tail of a signature does not raise the potential** in expectation, from a state where
every key with a revealed encoding is searched. -/
theorem expectedValue_encPot_revealTail_le {z : SimState N} (hord : EncOrdered z.2.known)
    (u : Fin N) (index : Index) (sel : Sel) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z)
      (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base := by
  have hsearch := expectedValue_encPot_searches_le pk
    (fun lay : Layer => (u, keyOn index lay)) hord
  simp only [← revealSearch_eq_searchProg] at hsearch
  have hwhole : ∀ z' ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun lay : Layer => revealSearch u (keyOn index lay) encodingAttemptLimit 0)).run z),
      ∀ w ∈ support ((simulateQ (lazySim (builder N).graph) (match Completeness.allSome z'.1 with
        | none => return none
        | some found => do
          let opening ← revealOpening u index sel
          let layers ← sequenceDep fun lay => some <$> revealLayer u index lay (found lay)
          return layers.map fun layers => (opening, layers))).run z'.2),
      w ∈ support ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z) := by
    intro z' hz' w hw
    unfold revealTail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨z', hz', hw⟩
  unfold revealTail
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine (expectedValue_mono_of_support fun z' hz' =>
    expectedValue_le_of_mem_support (c := encPot pk z'.2.2.known z'.2.2.base) fun w hw => ?_).trans
      hsearch
  obtain ⟨hk, hb⟩ := encLo_of_mem_revealTail hz' (hwhole z' hz' w hw)
    (knownLE_of_mem_simulateQ_lazySim _ _ hw)
  exact (encPot_congr hk fun _ _ _ _ => by rw [hb]).le

/-! ## A signature -/

/-- The base randomizer of a signature reveals no encoding and leaves the random oracle. -/
theorem encLo_of_mem_revealWalk {u : Fin N} {message : Message} {z : SimState N}
    {w : Randomness × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealWalk u message)).run z)) :
    (∀ u' key c, encLo w.2.2.known u' key c = encLo z.2.known u' key c) ∧
      w.2.2.base = z.2.base := by
  obtain ⟨T, hT⟩ := exists_knownT w.2.2.known
  have hst : w.2.2 = revealAllT T (walkCoords u message) z.2 :=
    congrArg (fun a => a.2.2) (of_mem_lazy_revealWalk hw hT)
  refine ⟨fun u' key c => ?_, by rw [hst, revealAllT_base]⟩
  unfold encLo
  rw [hst]
  refine revealAllT_known_of_not_mem T _ _ fun hmem => ?_
  unfold walkCoords at hmem
  rw [List.mem_singleton] at hmem
  simp [partC, randNode, ixNode] at hmem

/-- The base randomizer of a signature leaves the potential. -/
theorem encPot_of_mem_revealWalk {u : Fin N} {message : Message} {z : SimState N}
    {w : Randomness × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealWalk u message)).run z)) :
    encPot pk w.2.2.known w.2.2.base = encPot pk z.2.known z.2.base := by
  obtain ⟨hk, hb⟩ := encLo_of_mem_revealWalk hw
  exact encPot_congr hk fun _ _ _ _ => by rw [hb]

/-- **A signature does not raise the potential** in expectation, from a state where every key with
a revealed encoding is searched. -/
theorem expectedValue_encPot_signVia_le {z : SimState N} (hord : EncOrdered z.2.known)
    (pk₀ : PublicKey) (u : Fin N) (message : Message) :
    expectedValue ((simulateQ lazyGame (signVia pk₀ u message)).run z)
      (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base :=
  expectedValue_signVia_le (fun z : SimState N => EncOrdered z.2.known)
    (fun z : SimState N => encPot pk z.2.known z.2.base)
    (fun _ _ _ hz _ hw => by
      obtain ⟨hk, -⟩ := encLo_of_mem_revealWalk hw
      exact ⟨hz.congr hk, (encPot_of_mem_revealWalk hw).le⟩)
    (fun P root m R _ hz _ hw => by
      obtain ⟨hk, -⟩ := of_mem_lazyHash_digest P root m R hw
      exact ⟨hz.congr fun u key c => by rw [encLo, encLo, hk],
        encPot_of_mem_lazyHash_digest P root m R hw⟩)
    (fun u i sel _ hz => expectedValue_encPot_revealTail_le hz u i sel) pk₀ u message hord

/-! ## The game -/

/-- The potential of the collisions with signed encodings in the game: the potential, and
`sharing pk / 2^160` for every hash call left in the budget. -/
noncomputable def encGamePot (pk : Fin N → PublicKey) (qH : ℕ) (s : GameState N × SimState N) :
    ℝ≥0∞ :=
  encPot pk s.2.2.known s.2.2.base + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)

/-- No query of the adversary raises the potential of the collisions in expectation. -/
theorem encGamePot_step (qH : ℕ) :
    ∀ t (s : GameState N × SimState N), LInv pk s →
      expectedValue ((lazyStack qH pk t).run s) (fun w => encGamePot pk qH w.2) ≤
        encGamePot pk qH s := by
  refine expectedValue_lazyStack_le qH (encGamePot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => ?_) (fun request g z h _ => ?_)
  · change expectedValue _ (fun w : Rng × SimState N =>
        encPot pk w.2.2.known w.2.2.base +
        ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)) ≤
      encPot pk z.2.known z.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)
    rw [expectedValue_add, budget_succ hlt, ← add_assoc, add_right_comm, expectedValue_const]
    exact add_le_add_left (expectedValue_encPot_lazyHash_le h.1.fresh
      (fun _ _ _ _ hins => h.1.searched_of_ins hins) x) _
  · exact le_rfl
  · change expectedValue _ (fun w : Option (Signature × Index × Sel) × SimState N =>
        encPot pk w.2.2.known w.2.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)) ≤
      encPot pk z.2.known z.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)
    rw [expectedValue_add, expectedValue_const]
    exact add_le_add_left (expectedValue_encPot_signVia_le h.1.enc _ _ _) _

open Classical in
/-- **The collisions with signed encodings in the game**: their probability is at most the
potential at the start and `sharing pk / 2^160` per hash call of the adversary and of the
verification. -/
theorem expectedValue_encColl_le (qH : ℕ) (A : Main N) {z : SimState N} (hz : LInv pk ({}, z)) :
    expectedValue ((simulateQ lazyGame (play qH A pk)).run z)
        (fun b => if EncColl b.2.2.known b.2.2.base then 1 else 0) ≤
      encPot pk z.2.known z.2.base + (qH : ℝ≥0∞) * (sharing pk / 2 ^ 160) :=
  expectedValue_lazy_play_le qH A (encGamePot pk qH) (encGamePot_step qH) hz _
    fun _ _ hs => (indicator_encColl_le hs.1.params).trans le_self_add

open Classical in
/-- **The collisions with signed encodings, after the reveal of the public keys**: when the
revealed public keys are different, the game with them has a collision with a signed encoding with
probability at most `sharing pk / 2^160` per hash call of the adversary and of the
verification. -/
theorem expectedValue_encColl_le_start (qH : ℕ) (A : Main N) {w : (Fin N → PublicKey) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run
        ((State.init : State D Rng), Hidden.State.init ∅)))
    (hinj : Function.Injective w.1) :
    expectedValue ((simulateQ lazyGame (play qH A w.1)).run w.2)
        (fun b => if EncColl b.2.2.known b.2.2.base then 1 else 0) ≤
      (qH : ℝ≥0∞) * (sharing w.1 / 2 ^ 160) := by
  obtain ⟨-, hb, -, hk, -⟩ := start_of_mem_publicKeys hw
  have h := expectedValue_encColl_le qH A (linv_start hw hinj)
  rwa [encPot_eq_zero w.1 hk hb, zero_add] at h

end leanSphincs.MultiUser.Core

end
