module

public import Proof.Qrpm.Cost
public import Proof.Qrpm.FootHH
public import Proof.Quantum.Private.Verify

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private

theorem verify_HH (π : Permutation) (P : Word) (k : Seed) (T : Table) (r : Option Bases)
    (pk : PK) (f : F) : (Gen.verify (HH π P k T r) pk f.1.toList f.2).run =
      (Gen.verify (hashesOf π) pk f.1.toList f.2).run := by
  apply Private.verify_eq (hashesOf_sized π).keccak256
  intro x hx
  cases r with
  | none => rfl
  | some R => exact withBases_short R hx

noncomputable def pack (π : Permutation) (K : Permutation → Bytes × SecretKey)
    (sign : Permutation → SecretKey → Req → Resp) (verify : Permutation → PK → F → Bool)
    (keys : ∃ L : List BasisQuery, L.length ≤ 2^30 ∧ ∀ τ, Preserves π τ L → K π = K τ)
    (sigs : ∀ m, ∃ L : List BasisQuery, L.length ≤ 2^35 ∧
      ∀ τ, Preserves π τ L → sign π (K π).2 m = sign τ (K π).2 m)
    (ver : ∀ f, ∃ L : List BasisQuery, L.length ≤ 920 ∧
      ∀ τ, Preserves π τ L → verify π (K π).1 f = verify τ (K π).1 f) :
    Histories π (fun τ ↦ ⟨(K τ).1, sign τ (K τ).2, verify τ (K τ).1⟩) where
  key := keys.choose
  sign m := (sigs m).choose
  verify f := (ver f).choose
  key_length := keys.choose_spec.1
  sign_length m := (sigs m).choose_spec.1
  verify_length f := (ver f).choose_spec.1
  pk τ hk := congrArg Prod.fst (keys.choose_spec.2 τ hk)
  signed m τ hk hs := ((sigs m).choose_spec.2 τ hs).trans
    (congrArg (fun z ↦ sign τ z.2 m) (keys.choose_spec.2 τ hk))
  checked f τ hk hv := ((ver f).choose_spec.2 τ hv).trans
    (congrArg (fun z ↦ verify τ z.1 f) (keys.choose_spec.2 τ hk))

/-- Deterministic reference histories. Even repeated/adaptive sign requests and malformed
candidate signatures are covered, without including their internal calls in `q`. -/
noncomputable def histories (p : Profile) (P : Word) (k : Seed) (T : Table) (r : Option Bases)
    (π : Permutation) : Histories π (fun τ ↦ honest p zeros (HH τ P k T r)) := by
  classical
  let K (τ : Permutation) := (Gen.keygen (HH τ P k T r) zeros.toList p.b).run
  have hsk : (K π).2.WellFormed :=
    keygen_wellFormed _ (sized_HH π P k T r) zeros.toList Vector.length_toList p.b
  refine pack π K (fun τ sk m ↦ (Gen.sign (HH τ P k T r) sk m.toList).run)
    (fun τ pk f ↦ (Gen.verify (HH τ P k T r) pk f.1.toList f.2).run)
    (key_footprint π P k T r p) (sign_footprint π P k T r (K π).2 hsk) ?_
  intro f
  obtain ⟨L, hL, h⟩ := verifier_footprint π (K π).1 f
  refine ⟨L, hL, fun τ hτ ↦ ?_⟩
  exact (verify_HH π P k T r (K π).1 f).trans
    ((h τ hτ).trans (verify_HH τ P k T r (K π).1 f).symm)

end leanSphincs.QuantumGame.Qrpm
