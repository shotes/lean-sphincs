module

public import Proof.Quantum.StaticWave.SecretPlan

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Spec Private Stopped Security Concrete Qrom.Assembly.Chunks _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly

/-- Syntactic equality, before interpreting any effects. This lets the verifier use
an arbitrary completion of the disclosed SHAKE values instead of the secret table. -/
theorem verify_eq_of_hash {F : Type → Type} [Monad F] {H H' : Hashes F}
    (h : H.keccak256 = H'.keccak256) (pk m σ : Bytes) :
    Gen.verify H pk m σ = Gen.verify H' pk m σ := by
  have ht : Gen.treeNode H = Gen.treeNode H' := by
    funext P l t z i x
    simp only [Gen.treeNode, Gen.th, h]
  have hf : Gen.forsNode H = Gen.forsNode H' := by
    funext P t l c z i x
    simp only [Gen.forsNode, Gen.th, h]
  simp only [Gen.verify, Gen.digest, Gen.verifyLayer, Gen.forsPkFromSig, Gen.wotsPkFromSig,
    hf, ht, Gen.digits, Gen.chain, Gen.th, h]

variable {J : Type} [DecidableEq J] {V : J → Type} (p : Profile) (P : Word) (T : Table)

theorem surSlot_eq : @surSlot p.params = Surrogates.slot := by
  cases p <;> rfl

/-- The unused portion of the surrogate expansion is independent padding; its slot
is disjoint from every private location even for the automated profile. -/
def boundaryRows (J : Type) [DecidableEq J] : Finset (J ⊕ Loc) :=
  Finset.univ.image fun i : Fin 1024 ↦ .inr (Surrogates.slot, i)

theorem boundary_mem (i : Fin 1024) : Sum.inr (Surrogates.slot, i) ∈ boundaryRows J :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem boundary_not_keyed {s : @Position p.params} {c : Loc}
    (hc : letI := p.params; locOf (shakeBytes_profile p) s = some c) :
    Sum.inr c ∉ boundaryRows J := by
  let _ := p.params
  intro h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
  have hslot : c.1 = surSlot := (congrArg Prod.fst (Sum.inr.inj hj)).symm.trans (surSlot_eq p).symm
  cases s with
  | chain l t a i z =>
    simp only [locOf] at hc
    split at hc
    · cases hc; exact chainLoc_fst_ne_surSlot l t a i hslot
    · cases hc
  | fleaf i κ j => cases hc; exact leafLoc_fst_ne_surSlot (shakeBytes_profile p) i κ j hslot
  | _ => cases hc

noncomputable def boundary (V : J → Type) : Fetch (Field V) Table where
  need := boundaryRows J
  decode u := fun _ ↦ unchunk fun i ↦ u ⟨.inr (Surrogates.slot, i), boundary_mem i⟩

/-- Only the public slot of this completion is used. -/
theorem boundary_get (r : (j : J) → V j) :
    (boundary V).get (assign r T) Surrogates.slot = T Surrogates.slot :=
  unchunk_chunk (T Surrogates.slot)

theorem nodes_congr {T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    Surrogates.nodes p T' = Surrogates.nodes p T := by rw [Surrogates.nodes, Surrogates.nodes, h]

theorem surrogate_congr {T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    letI := p.params
    Qrom.Graph.surT (Wots.shakeTable P T') Wots.privSeed =
      Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed := by
  let _ := p.params
  funext l
  rw [surT_eq P T' (shakeBytes_profile p), surT_eq P T (shakeBytes_profile p),
    split_apply, split_apply]
  change digestOf (chunk (T' surSlot) _) = digestOf (chunk (T surSlot) _)
  rw [surSlot_eq p, h]

theorem par_bytes :
    letI := p.params
    bytesLE hashBytes (Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed) = P.toList := by
  let _ := p.params
  have h := Wots.parameter_eq p (G := fun _ ↦ List.replicate 32 0) (fun _ ↦ List.length_replicate)
    P T zeroBases
  rw [typedKey_eq] at h
  exact h.symm

theorem par_congr (T' : Table) :
    letI := p.params
    Qrom.Graph.parT (Wots.shakeTable P T') Wots.privSeed =
      Qrom.Graph.parT (Wots.shakeTable P T) Wots.privSeed := by
  let _ := p.params
  exact bytesLE_injective ((par_bytes p P T').trans (par_bytes p P T).symm)

end leanSphincs.QuantumGame.StaticWave.GraphSigner
