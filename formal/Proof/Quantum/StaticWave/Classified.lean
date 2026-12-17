module

public import Proof.Quantum.StaticWave.Experiment
public import Proof.Quantum.StaticWave.WotsTables
public import Proof.Quantum.Classification.Fixed
public import Proof.Quantum.Codec.Honest

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Stopped Wots Security.QuantumClassification leanSphincs.Quantum
  Concrete OracleComp OracleSpec _root_.Quantum
open scoped ENNReal

variable (p : Profile) (G : Hash) (P : Word) (T : Table) (R : Bases)

/-- A statement about the output log and the material. No verification or
freshness test occurs in this predicate. The typed log keeps every occurrence. -/
def classified (o : Output) : Prop :=
  letI := p.params
  letI : ShakeTable := ⟨shakeTable P T⟩
  let f := keccakTable (withBases G R)
  let k := fixedKeys f (shakeTable P T) privSeed
  Event f k.1 privSeed (o.2.map fun e ↦ (decMessage e.1, e.2.map (decSignature p)))
    (decMessage o.1.1) (decSignature p o.1.2)

/-- Both cutoffs are part of the signing algorithm here. The verifier can
be dropped from the runtime when testing `classified` on the resulting law. -/
noncomputable def capped : Honest :=
  letI := p.params
  letI : ShakeTable := ⟨shakeTable P T⟩
  { detached p G P T R with sign := fun m ↦
    (evalWithAnswerFn (keccakTable (withBases G R)) (Truncation.analysisSign
      (Truncation.scanCutoff p) (typedKey p G P T R) (decMessage m)
        : OracleComp HashSpec (Option Signature))).map encSignature }

variable {G} (len : ∀ x, (G x).length = 32)
include len

theorem detached_classified {o : Output} (hl : LogFits (detached p G P T R).sign o.2)
    (hw : wins (detached p G P T R) o) : classified p G P T R o := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  have hH := @hashesAgree p.params _ (length_withBases len R) P T
  have hv := hw.1
  change (honest p zeros (hashes (withBases G R) P zeros T)).verify o.1 = true at hv
  rw [Codec.honest_verify (p := p) hH zeros o.1, Bool.and_eq_true, decide_eq_true_eq] at hv
  have heq (e : Req × Resp) (he : e ∈ o.2) :
      e.2 = Option.map encSignature (fixedSign (keccakTable (withBases G R)) (shakeTable P T)
        (fixedKeys (keccakTable (withBases G R)) (shakeTable P T) privSeed).2 (decMessage e.1)) := by
    rw [← hl e he]
    exact Codec.honest_sign (p := p) hH zeros e.1
  have hdec (s : Option Signature) :
      (s.map encSignature).map (decSignature p) = s := by
    cases s <;> simp [Codec.decSignature_encSignature]
  refine win_implies_event_fixed (keccakTable (withBases G R)) (shakeTable P T)
    (keptHeight_top_pos p) privSeed _ (fun entry he ↦ ?_) (decMessage o.1.1)
      (decSignature p o.1.2) hv.2 ?_
  · obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp he
    simp only [heq e hmem, hdec]
  · rintro ⟨_, ht, hm, hs⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hm' : e.1 = o.1.1 := by
      have h : encMessage (decMessage e.1) = encMessage (decMessage o.1.1) := congrArg encMessage hm
      rw [encMessage_decMessage, encMessage_decMessage] at h
      exact Vector.toList_inj.mp h
    have hs' : e.2 = some o.1.2 := by
      change e.2.map (decSignature p) = some (decSignature p o.1.2) at hs
      rw [heq e he, hdec] at hs
      rw [heq e he, hs, Option.map_some, encSignature_decSignature p _ hv.1]
    exact hw.2 ((Prod.ext hm' hs' : e = (o.1.1, some o.1.2)) ▸ he)

theorem bounded_eq_detached (hg : Good p G P T) :
    boundedHonest p G P T R = detached p G P T R := by
  have h := detached_local p len P T zeroBases R
  have hs : (boundedHonest p G P T R).sign = (detached p G P T R).sign := by
    funext m
    exact (Digest.scanned p G P T id _ (fun _ ↦ bytesLE_ofBytesLE (len _)) len hg m (R m)).symm.trans
      ((detached_local p len P T (fun _ ↦ R m) R).2.2 m rfl)
  change Honest.mk (detached p G P T zeroBases).pk (boundedHonest p G P T R).sign
    (detached p G P T zeroBases).verify = _
  rw [h.1, hs, h.2.1]

theorem capped_eq_detached (hg : Good p G P T) (hb : ¬Bad p G P T) :
    capped p G P T R = detached p G P T R := by
  exact congrArg (fun s ↦ { detached p G P T R with sign := s })
    (funext fun m ↦ (detached_sign_eq p len P T R hb hg m).symm)

variable {I : Type} {Rg : I → QReg} (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg)

omit len in
noncomputable def classifiedMass (G : Hash) : ℝ≥0∞ :=
  lawOf O (Surrogates.reveal p T (capped p G P T R)) a {o | classified p G P T R o}

theorem capped_le_classified (hg : Good p G P T) (hb : ¬Bad p G P T) :
    winOf O (Surrogates.reveal p T (boundedHonest p G P T R)) a ≤
      classifiedMass p P T R O a G := by
  classical
  rw [bounded_eq_detached p P T R len hg, classifiedMass, capped_eq_detached p P T R len hg hb,
    winOf, lawOf_eq_tsum, lawOf_eq_tsum]
  refine tsum_le_tsum fun o ↦ ?_
  by_cases hl : LogFits (detached p G P T R).sign o.2
  · by_cases hw : wins (Surrogates.reveal p T (detached p G P T R)) o
    · have hc := detached_classified p P T R len hl hw
      rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hw), Set.indicator_of_mem (Set.mem_ofPred.mpr hc)]
    · rw [Set.indicator_of_notMem (mt Set.mem_ofPred.mp hw), zero_mul, zero_mul]
      exact zero_le
  · have hn : ¬LogFits (Surrogates.reveal p T (detached p G P T R)).sign o.2 := hl
    rw [flag_false hn, mul_zero, zero_mul]
    exact zero_le

theorem scan_le_classified (A : Action Rg) (hg : Good p G P T) :
    scanWin p G P T (unitaryOracle A) a ≤
      (avg fun R ↦ classifiedMass p P T R (unitaryOracle A) (Surrogates.forget p a) G) +
        flag (Bad p G P T) := by
  rw [← announced_forget]
  by_cases hb : Bad p G P T
  · rw [flag_true hb]
    exact (announced_le ..).trans le_add_self
  · rw [flag_false hb, add_zero]
    exact avg_mono fun R ↦ capped_le_classified p P T R len _ _ hg hb

end leanSphincs.QuantumGame.StaticWave
