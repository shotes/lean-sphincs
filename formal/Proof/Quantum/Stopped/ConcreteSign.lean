module

public import Proof.Quantum.Stopped.Concrete

@[expose] public section

/-!
# The typed signer runs the stopped scan

Under a fixed Keccak-256 table `f`, the randomizer scan `signDigestLoop … L R` returns the first
landing offset of the window `R, R + 1, …, R + L - 1` (modulo `2^160`), and as a stopped search it is
`grindR` on the window of `messageDigestInput` with the landing test `digestLands`: the scan returns
`(R*, idx)` exactly when the accepted cell of the transcript is the digest call of `R*`, and
`idx` is the index of that call. The truncated signer `signWith wcut L` returns a signature only
with the accepted randomizer of the window from its base `R₀`, and fails on an exhausted window.
On the good tables of `Truncation/Agreement.lean` the full signer returns the same signature.

With the cutoff `limit p`: the automated `L = 1` tries the base `R₀` alone, so a signature carries
`R₀` itself; the standard `L = 2^20` returns the first landing randomizer among `R₀ + i`,
`i < 2^20`, after recorded rejections of all earlier ones, in a window without repeats.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Stopped

open Concrete Seeded Security Quantum.Truncation

variable [Params] (f : QueryImpl HashSpec Id)

/-! ### The scan -/

/-- The scan from `R` returns the first landing offset of the `L` randomizers from `R`. -/
theorem eval_signDigestLoop_find (secretKey : SecretKey) (message : Message) :
    ∀ (L : ℕ) (r : Randomness),
      evalWithAnswerFn f (signDigestLoop secretKey message L r
          : OracleComp HashSpec (Option (Randomness × Index))) =
        ((List.range L).find? fun i ↦ digestLands (hashRead f (messageDigestInput secretKey.parameter
            secretKey.root message (r + BitVec.ofNat _ i)))).map
          fun i ↦ (r + BitVec.ofNat _ i, blockIndex (hashRead f (messageDigestInput secretKey.parameter
            secretKey.root message (r + BitVec.ofNat _ i)))) := by
  intro L
  induction L with
  | zero => intro r; simp [Seeded.signDigestLoop]
  | succ L ih =>
      intro r
      have h0 : r + BitVec.ofNat digestBits 0 = r := by simp
      have hs : ∀ i, r + BitVec.ofNat digestBits (i + 1) = r + 1 + BitVec.ofNat digestBits i :=
        fun i ↦ (randomness_succ_add r i).symm
      have hatt : ∀ r' : Randomness, evalWithAnswerFn f (signAttempt secretKey message r'
          : OracleComp HashSpec (Option Index)) =
          if Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root
            message r'))) then
            some (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root
              message r')))
          else none :=
        eval_signAttempt f secretKey message
      simp only [Seeded.signDigestLoop, evalWithAnswerFn_bind, hatt,
        List.range_succ_eq_map, List.find?_cons, List.find?_map, Function.comp_def,
        Nat.succ_eq_add_one, h0, hs]
      by_cases hl : Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root
          message r)))
      · simp only [hl, ↓reduceIte, digestLands, decide_true, Option.map_some, h0, evalWithAnswerFn_pure]
      · simp only [hl, ↓reduceIte, digestLands, decide_false]
        rw [ih, Option.map_map]
        simp only [digestLands, Function.comp_def, Nat.succ_eq_add_one, hs]

/-- The index returned with a randomizer is the index of its digest call. -/
theorem eval_signDigestLoop_index {secretKey : SecretKey} {message : Message} {L : ℕ}
    {r : Randomness} {found : Randomness × Index}
    (h : evalWithAnswerFn f (signDigestLoop secretKey message L r
      : OracleComp HashSpec (Option (Randomness × Index))) = some found) :
    found.2 = blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message found.1)) := by
  rw [eval_signDigestLoop_find] at h
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- **The scan is the stopped search.** Read as its digest call, the result of the scan from a
base is the accepted cell of `grindR` on the window of digest inputs from that base. -/
theorem eval_signDigestLoop_map (secretKey : SecretKey) (message : Message) (L : ℕ) (b : Base) :
    (evalWithAnswerFn f (signDigestLoop secretKey message L (toRand b)
        : OracleComp HashSpec (Option (Randomness × Index)))).map
      (fun found ↦ (messageDigestInput secretKey.parameter secretKey.root message found.1,
        hashRead f (messageDigestInput secretKey.parameter secretKey.root message found.1))) =
      accepted digestLands
        (grindR digestLands (hashRead f) (window (digestAddr secretKey.parameter secretKey.root message) b L)) := by
  rw [eval_signDigestLoop_find, accepted_grindR_window, Option.map_map]
  simp only [digestAddr, toRand_add_ofNat]
  rfl

/-- The scan returns `(R*, idx)` exactly when the stopped search accepts the digest call of `R*`,
and `idx` is its index. -/
theorem eval_signDigestLoop_eq_some_iff (secretKey : SecretKey) (message : Message) (L : ℕ)
    (b : Base) {r : Randomness} {index : Index} :
    evalWithAnswerFn f (signDigestLoop secretKey message L (toRand b)
        : OracleComp HashSpec (Option (Randomness × Index))) = some (r, index) ↔
      accepted digestLands
          (grindR digestLands (hashRead f) (window (digestAddr secretKey.parameter secretKey.root message) b L)) =
        some (messageDigestInput secretKey.parameter secretKey.root message r,
          hashRead f (messageDigestInput secretKey.parameter secretKey.root message r)) ∧
      index = blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message r)) := by
  rw [← eval_signDigestLoop_map]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, eval_signDigestLoop_index f h⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨⟨r', i'⟩, h', hg⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, -, -, hr⟩ := Security.messageDigestInput_injective (congrArg Prod.fst hg)
    subst hr
    rw [h']
    exact congrArg some (Prod.ext rfl (eval_signDigestLoop_index f h'))

/-- The scan fails exactly when the stopped search exhausts the window. -/
theorem eval_signDigestLoop_eq_none_iff (secretKey : SecretKey) (message : Message) (L : ℕ)
    (b : Base) :
    evalWithAnswerFn f (signDigestLoop secretKey message L (toRand b)
        : OracleComp HashSpec (Option (Randomness × Index))) = none ↔
      accepted digestLands
        (grindR digestLands (hashRead f) (window (digestAddr secretKey.parameter secretKey.root message) b L)) =
          none := by
  rw [← eval_signDigestLoop_map, Option.map_eq_none_iff]

/-! ### The signer -/

/-- The base randomizer `R₀` of a message under the table. -/
abbrev baseOf (secretKey : SecretKey) (message : Message) : Randomness :=
  evalWithAnswerFn f (deriveRandomizer secretKey.prf secretKey.parameter message
    : OracleComp HashSpec Randomness)

/-- The transcript of the signer's stopped scan of `L` randomizers from `R₀`: every visited
digest input with its answer, the rejections and the accepted cell (or the last rejection on
exhaustion). -/
def signTranscript (secretKey : SecretKey) (message : Message) (L : ℕ) :
    List (HashInput × HashOutput) :=
  grindR digestLands (hashRead f)
    (window (digestAddr secretKey.parameter secretKey.root message) (ofRand (baseOf f secretKey message)) L)

variable [ShakeTable]

/-- A signature of the truncated signer carries a randomizer that the scan from `R₀` returns. -/
theorem eval_signWith_loop {wcut L : ℕ} {secretKey : SecretKey} {message : Message}
    {signature : Signature}
    (h : evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    ∃ index, evalWithAnswerFn f (signDigestLoop secretKey message L (baseOf f secretKey message)
      : OracleComp HashSpec (Option (Randomness × Index))) = some (signature.randomness, index) := by
  simp only [signWith, evalWithAnswerFn_bind] at h
  generalize evalWithAnswerFn f (signDigestLoop secretKey message L (baseOf f secretKey message)
    : OracleComp HashSpec (Option (Randomness × Index))) = res at h ⊢
  rcases res with _ | ⟨r, i⟩
  · simp at h
  · simp only [evalWithAnswerFn_bind] at h
    split at h
    · simp only [evalWithAnswerFn_pure, Option.some.injEq] at h
      exact ⟨i, by rw [← h]⟩
    · simp at h

/-- **Agreement with the stopped search.** A signature of the truncated signer carries the
accepted randomizer of the transcript from `R₀`. -/
theorem eval_signWith_accepted {wcut L : ℕ} {secretKey : SecretKey} {message : Message}
    {signature : Signature}
    (h : evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    accepted digestLands (signTranscript f secretKey message L) =
      some (messageDigestInput secretKey.parameter secretKey.root message signature.randomness,
        hashRead f (messageDigestInput secretKey.parameter secretKey.root message signature.randomness)) := by
  obtain ⟨index, hloop⟩ := eval_signWith_loop f h
  rw [← toRand_ofRand (baseOf f secretKey message)] at hloop
  exact ((eval_signDigestLoop_eq_some_iff f secretKey message L _).mp hloop).1

/-- An exhausted window is a failure of the truncated signer. -/
theorem eval_signWith_eq_none {wcut L : ℕ} {secretKey : SecretKey} {message : Message}
    (h : accepted digestLands (signTranscript f secretKey message L) = none) :
    evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature)) = none := by
  cases hs : evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature)) with
  | none => rfl
  | some signature => rw [eval_signWith_accepted f hs] at h; cases h

/-- On good windows the stopped search from any base accepts. -/
theorem accepted_isSome_of_windowsGood {secretKey : SecretKey} {L : ℕ}
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (message : Message) (b : Base) :
    (accepted digestLands
      (grindR digestLands (hashRead f) (window (digestAddr secretKey.parameter secretKey.root message) b L))).isSome := by
  obtain ⟨found, hfound⟩ := eval_signDigestLoop_isSome f secretKey message L (toRand b)
    (hwin message _)
  rw [← eval_signDigestLoop_map, hfound]
  rfl

/-- **The full signer on the good tables.** If every key on the path of a kept index finds a counter
among its first `wcut` and every window of `L` randomizers digestLands (the good tables of
`Truncation/Agreement.lean`), the real signer and the truncated signer return one signature, and
its randomizer is the accepted cell of the stopped scan of `L` randomizers from `R₀`. -/
theorem eval_sign_accepted (wcut L : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root L) (message : Message) :
    ∃ signature : Signature,
      evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) =
        some signature ∧
      evalWithAnswerFn f (signWith wcut L secretKey message : OracleComp HashSpec (Option Signature)) =
        some signature ∧
      accepted digestLands (signTranscript f secretKey message L) =
        some (messageDigestInput secretKey.parameter secretKey.root message signature.randomness,
          hashRead f (messageDigestInput secretKey.parameter secretKey.root message signature.randomness)) := by
  obtain ⟨signature, hs⟩ :=
    Option.isSome_iff_exists.mp (eval_signWith_isSome f wcut L secretKey hkeys hwin message)
  exact ⟨signature, (eval_signWith_eq_sign f wcut L hw hL secretKey hkeys hwin message).symm.trans hs,
    hs, eval_signWith_accepted f hs⟩

/-! ### The cutoffs -/

theorem cutoff_automated : limit .automated = 1 := rfl

theorem cutoff_standard : limit .standard = 2 ^ 20 := rfl

theorem cutoff_pos (p : Spec.Profile) : 0 < limit p := by
  cases p <;> simp [limit]

theorem cutoff_le_digestAttemptLimit (p : Spec.Profile) : limit p ≤ digestAttemptLimit := by
  cases p <;> simp [limit, digestAttemptLimit]

theorem cutoff_le_bases (p : Spec.Profile) : limit p ≤ 2 ^ 160 := by
  cases p <;> simp [limit]

/-- The signer's transcript at a cutoff repeats no digest input. -/
theorem signTranscript_nodup (secretKey : SecretKey) (message : Message) (p : Spec.Profile) :
    ((signTranscript f secretKey message (limit p)).map Prod.fst).Nodup :=
  nodup_keys_grindR _ _ (digestWindow_nodup _ _ _ _ (cutoff_le_bases p))

/-- A signature of the truncated signer at a cutoff carries the first landing randomizer among
`R₀ + i`, `i < limit p`. -/
theorem eval_signWith_limit {wcut : ℕ} {p : Spec.Profile} {secretKey : SecretKey}
    {message : Message} {signature : Signature}
    (h : evalWithAnswerFn f (signWith wcut (limit p) secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    ∃ i < limit p, signature.randomness = baseOf f secretKey message + BitVec.ofNat _ i ∧
      Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
        signature.randomness))) ∧
      ∀ j < i, ¬ Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
        (baseOf f secretKey message + BitVec.ofNat _ j)))) := by
  obtain ⟨index, hloop⟩ := eval_signWith_loop f h
  rw [eval_signDigestLoop_find] at hloop
  obtain ⟨i, hi, hg⟩ := Option.map_eq_some_iff.mp hloop
  obtain ⟨hland, hmem, hbefore⟩ := List.find?_range_eq_some.mp hi
  have hr := (Prod.mk.inj hg).1
  refine ⟨i, List.mem_range.mp hmem, hr.symm, ?_, fun j hj ↦ ?_⟩
  · rw [← hr]
    simpa [digestLands] using hland
  · simpa [digestLands] using hbefore j hj

/-! ### The automated cutoff `L = 1` -/

/-- At `L = 1` the transcript is the single digest call of `R₀`. -/
theorem signTranscript_automated (secretKey : SecretKey) (message : Message) :
    signTranscript f secretKey message (limit .automated) =
      [(messageDigestInput secretKey.parameter secretKey.root message (baseOf f secretKey message),
        hashRead f (messageDigestInput secretKey.parameter secretKey.root message (baseOf f secretKey message)))] := by
  rw [signTranscript, cutoff_automated, grindR_window_one]
  simp only [digestAddr, toRand_ofRand]

/-- At `L = 1` the scan is one attempt at its start. -/
theorem eval_signDigestLoop_one (secretKey : SecretKey) (message : Message) (r : Randomness) :
    evalWithAnswerFn f (signDigestLoop secretKey message 1 r
        : OracleComp HashSpec (Option (Randomness × Index))) =
      if Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message r))) then
        some (r, blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message r)))
      else none := by
  have h0 : r + BitVec.ofNat digestBits 0 = r := by simp
  rw [eval_signDigestLoop_find, List.range_one, List.find?_singleton]
  by_cases hl : Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message r)))
  · simp only [h0, digestLands, hl, decide_true, ↓reduceIte, Option.map_some]
  · simp only [h0, digestLands, hl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- **Automated signer.** At `L = 1` a signature carries the base randomizer `R₀` itself, which
digestLands: only an immediate success signs. -/
theorem eval_signWith_automated {wcut : ℕ} {secretKey : SecretKey} {message : Message}
    {signature : Signature}
    (h : evalWithAnswerFn f (signWith wcut (limit .automated) secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    signature.randomness = baseOf f secretKey message ∧
      Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
        (baseOf f secretKey message)))) := by
  obtain ⟨i, hi, hr, hland, -⟩ := eval_signWith_limit f h
  rw [cutoff_automated, Nat.lt_one_iff] at hi
  subst hi
  have hr' : signature.randomness = baseOf f secretKey message := by simpa using hr
  exact ⟨hr', hr' ▸ hland⟩

/-- At `L = 1` a non-landing `R₀` is a failure of the truncated signer. -/
theorem eval_signWith_automated_eq_none {wcut : ℕ} {secretKey : SecretKey} {message : Message}
    (h : ¬ Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
      (baseOf f secretKey message))))) :
    evalWithAnswerFn f (signWith wcut (limit .automated) secretKey message
      : OracleComp HashSpec (Option Signature)) = none := by
  cases hs : evalWithAnswerFn f (signWith wcut (limit .automated) secretKey message
      : OracleComp HashSpec (Option Signature)) with
  | none => rfl
  | some signature => exact absurd (eval_signWith_automated f hs).2 h

/-- **Automated full signer on the good tables.** The real signer returns the signature of the
truncated signer at `L = 1`, whose randomizer is `R₀`. -/
theorem eval_sign_automated (wcut : ℕ) (hw : wcut ≤ encodingAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root (limit .automated)) (message : Message) :
    ∃ signature : Signature,
      evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) =
        some signature ∧
      evalWithAnswerFn f (signWith wcut (limit .automated) secretKey message
        : OracleComp HashSpec (Option Signature)) = some signature ∧
      signature.randomness = baseOf f secretKey message := by
  obtain ⟨signature, hsign, hs, -⟩ :=
    eval_sign_accepted f wcut _ hw (cutoff_le_digestAttemptLimit _) secretKey hkeys hwin message
  exact ⟨signature, hsign, hs, (eval_signWith_automated f hs).1⟩

/-! ### The standard cutoff `L = 2^20` -/

/-- **Standard signer.** At `L = 2^20` a signature carries the first landing randomizer `R₀ + i`,
`i < 2^20`; the transcript records the rejections of `R₀, …, R₀ + i - 1` and then the accepted
call, without repeated inputs. -/
theorem eval_signWith_standard {wcut : ℕ} {secretKey : SecretKey} {message : Message}
    {signature : Signature}
    (h : evalWithAnswerFn f (signWith wcut (limit .standard) secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    (∃ i < 2 ^ 20, signature.randomness = baseOf f secretKey message + BitVec.ofNat _ i ∧
      Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
        signature.randomness))) ∧
      ∀ j < i, ¬ Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
        (baseOf f secretKey message + BitVec.ofNat _ j))))) ∧
    (∃ pre : List HashInput, (∀ d ∈ pre, digestLands (hashRead f d) = false) ∧
      signTranscript f secretKey message (limit .standard) =
        (pre ++ [messageDigestInput secretKey.parameter secretKey.root message signature.randomness]).map
          fun d ↦ (d, hashRead f d)) ∧
    ((signTranscript f secretKey message (limit .standard)).map Prod.fst).Nodup := by
  refine ⟨eval_signWith_limit f h, ?_, signTranscript_nodup f secretKey message _⟩
  obtain ⟨pre, suf, hds, hpre, hd, -⟩ :=
    (accepted_grindR_eq_some_iff _ _ _ _).mp (eval_signWith_accepted f h)
  refine ⟨pre, hpre, ?_⟩
  rw [signTranscript, hds]
  exact grindR_land _ _ hpre hd

/-- **Standard full signer on the good tables.** The real signer returns the signature of the
truncated signer at `L = 2^20`, whose randomizer is the first landing one among `R₀ + i`,
`i < 2^20`. -/
theorem eval_sign_standard (wcut : ℕ) (hw : wcut ≤ encodingAttemptLimit) (secretKey : SecretKey)
    (hkeys : ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome)
    (hwin : WindowsGood f secretKey.parameter secretKey.root (limit .standard)) (message : Message) :
    ∃ signature : Signature,
      evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) =
        some signature ∧
      evalWithAnswerFn f (signWith wcut (limit .standard) secretKey message
        : OracleComp HashSpec (Option Signature)) = some signature ∧
      accepted digestLands (signTranscript f secretKey message (limit .standard)) =
        some (messageDigestInput secretKey.parameter secretKey.root message signature.randomness,
          hashRead f (messageDigestInput secretKey.parameter secretKey.root message signature.randomness)) ∧
      ∃ i < 2 ^ 20, signature.randomness = baseOf f secretKey message + BitVec.ofNat _ i ∧
        ∀ j < i, ¬ Landed (blockIndex (hashRead f (messageDigestInput secretKey.parameter secretKey.root message
          (baseOf f secretKey message + BitVec.ofNat _ j)))) := by
  obtain ⟨signature, hsign, hs, hacc⟩ :=
    eval_sign_accepted f wcut _ hw (cutoff_le_digestAttemptLimit _) secretKey hkeys hwin message
  obtain ⟨i, hi, hr, -, hbefore⟩ := eval_signWith_limit f hs
  exact ⟨signature, hsign, hs, hacc, i, hi, hr, hbefore⟩

end leanSphincs.QuantumGame.Stopped
