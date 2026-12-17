module

public import Proof.Qrpm.Multi.Freeze
public import Proof.Qrpm.Assembly.GraphCapped

@[expose] public section

/-!
# The masked patch law of the whole forest (multi-user QRPM)

`avg_spongePerm` is applied **once**, to the whole payoff: a test `F ≤ 1` of the uniform Keccak
permutation is at most its average over the base permutation `π`, the coordinates
`y : Fin n → Round → X` of all users and one joint key `f`, on the joint cap-injectivity indicator,
of the run against the frozen hardware of the whole forest with fresh `t`, plus the joint mask's
bad mass (`avg_perm_le_frozenJ`). Per profile the patch is paid once, `≤ 2^-302` for `n ≤ 2^40`
users with injective public words (`avg_perm_le_frozenJ_profile`, `patch_world_le`), replacing,
not multiplying, the scalar `2^-358`.

On the indicator, for every `t`, the hardware realizes every user's coordinates
(`tab_overwriteJ`), so each user's honest structural Keccak-256 values are its labels
(`keccakOf_labJ`). The scalar consequences restrict to each user: consistency, public data and
coordinates (`consistent_materialJ`, `dataCorrect_materialJ`, `coordinatesCorrect_materialJ`), the
root and public key (`root_materialJ`, `honestAt_pkJ`), and the capped signer
(`capped_from_pathsJ`), each a function of that user's `y i` and private material alone.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.Graph leanSphincs.Security.PrunedGraph leanSphincs.Concrete
  Paths Core Spec Private Stopped StaticWave Completeness GraphSigner
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat)

private theorem swap_avg3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (g : A → B → C → ℝ≥0∞) :
    avg (fun a ↦ avg fun b ↦ avg (g a b)) = avg fun c ↦ avg fun a ↦ avg fun b ↦ g a b c :=
  (avg_congr (fun a ↦ avg_comm (g a))).trans (avg_comm _)

/-- **The global patch, for any payoff `F ≤ 1` of the permutation.** -/
theorem avg_perm_le_frozenJ (F : Permutation → ℝ≥0∞) (hF : ∀ σ, F σ ≤ 1) :
    avg F ≤ (avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Fin n → Round → X ↦ avg fun f ↦
      flag (Function.Injective (capJ M π y f)) * avg fun t ↦
        F (toKeccak (spongePerm (overwrite (frozenJ M π y f) t) π))) + maskBadJ M := by
  refine (avg_perm_leJ M F hF).trans (add_le_add (le_of_eq (avg_congr fun π ↦ ?_)) le_rfl)
  rw [swap_avg3]
  refine avg_congr fun y ↦ ?_
  rw [← avg_keys]
  exact freeze_lawJ M π y (fun t ↦ F (toKeccak (spongePerm t π)))

variable (π : Equiv.Perm (X × Z)) (y : Fin n → Round → X)

/-- **The hardware realizes every user's coordinates.** On the joint indicator, at the functions
`overwrite (frozenJ M π y f) t`, for every `t`, user `i`'s structural rounds output `y i`. -/
theorem tab_overwriteJ {f : JointKey} (hf : Function.Injective (capJ M π y f))
    (t : SpongeKeys X Z) (i : Fin n) :
    (table (M i) π (overwrite (frozenJ M π y f) t).2.1 (overwrite (frozenJ M π y f) t).2.2).tab
      (overwrite (frozenJ M π y f) t).1 = y i := by
  obtain ⟨h, kk⟩ := t
  obtain ⟨u, rfl⟩ := keys.surjective kk
  rw [overwrite_frozenJ]
  obtain ⟨hm, hc, -⟩ := stopped_keysJ M π y f _ (program_rowsJ M π y f u)
  set g := program (rowsJ M π y f) u
  have hi : (tableJ M π (keys f).1 (keys f).2).Inj (Function.uncurry y) := hf
  have hJ : (tableJ M π (keys g).1 (keys g).2).tab
      ((tableJ M π (keys f).1 (keys f).2).fillV (Function.uncurry y) h) = Function.uncurry y := by
    refine MaskTable.tab_unique fun w ↦ ?_
    have e1 : (tableJ M π (keys g).1 (keys g).2).cell w (Function.uncurry y) =
        (tableJ M π (keys f).1 (keys f).2).cell w (Function.uncurry y) := congrFun hc w
    have e2 : (tableJ M π (keys g).1 (keys g).2).off w (Function.uncurry y) =
        (tableJ M π (keys f).1 (keys f).2).off w (Function.uncurry y) :=
      congrArg Prod.fst (congrFun hm w)
    rw [e1, e2, MaskTable.fillV, MaskTable.fill_cell hi, add_sub_cancel]
  funext r
  rw [← tableJ_tab M π (keys g).1 (keys g).2 _ (i, r), hJ]
  rfl

/-- **The actual transformed permutation computes every user's labels.** -/
theorem keccakOf_labJ {f : JointKey} (hf : Function.Injective (capJ M π y f))
    (t : SpongeKeys X Z) (i : Fin n) (s : Position) (hs : (M i).ovr s = none) :
    Spec.keccakOf (toKeccak (spongePerm (overwrite (frozenJ M π y f) t) π))
      (canonicalGraphInput (M i).P (M i).ots (M i).fts s (lab (M i) (y i))) = lab (M i) (y i) s := by
  have e := agrees_lab (M i) π (overwrite (frozenJ M π y f) t).2.1
    (overwrite (frozenJ M π y f) t).2.2 (overwrite (frozenJ M π y f) t).1 s hs
  rw [tab_overwriteJ M π y hf t i] at e
  exact (keccakOf_sigmaOf _ _).trans e

end scheme

/-! ## Per profile -/

/-- **The global patch per profile**: paid once, `2^-302` for `n ≤ 2^40` injective public words. -/
theorem avg_perm_le_frozenJ_profile (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) {A : Fin n → Word}
    (T : Fin n → Table) (hA : Function.Injective A) (F : @Permutation → ℝ≥0∞)
    (hF : ∀ σ, F σ ≤ 1) :
    letI := p.params
    avg F ≤ (avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Fin n → Round → X ↦ avg fun f ↦
      flag (Function.Injective (capJ (mats p A T) π y f)) * avg fun t ↦
        F (toKeccak (spongePerm (overwrite (frozenJ (mats p A T) π y f) t) π))) +
      ((2 : ℝ≥0∞) ^ 302)⁻¹ :=
  letI := p.params
  (avg_perm_le_frozenJ (mats p A T) F hF).trans (add_le_add le_rfl (maskBadJ_profile p hn T hA))

/-- The frozen payoff of a world: the joint indicator, then fresh `t` against the hardware of the
whole forest. -/
noncomputable def frozenWorld (p : Profile) {n : ℕ} (G : (Fin n → Word) → (Fin n → Table) →
    Permutation → ℝ≥0∞) (A : Fin n → Word) (T : Fin n → Table) : ℝ≥0∞ :=
  letI := p.params
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Fin n → Round → X ↦ avg fun f ↦
    flag (Function.Injective (capJ (mats p A T) π y f)) * avg fun t ↦
      G A T (toKeccak (spongePerm (overwrite (frozenJ (mats p A T) π y f) t) π))

/-- **One full-payoff patch over the private worlds.** For any payoff `G ≤ 1` of the private
material of all users and the shared permutation, with the public-word injectivity kept as an
outer flag, the global patch costs `2^-302` once. -/
theorem patch_world_le (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40)
    (G : (Fin n → Word) → (Fin n → Table) → Permutation → ℝ≥0∞) (hG : ∀ A T σ, G A T σ ≤ 1) :
    (avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦
      flag (Function.Injective A) * avg fun σ : Permutation ↦ G A T σ) ≤
      (avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦
        flag (Function.Injective A) * frozenWorld p G A T) + ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
  have h1 : ∀ A : Fin n → Word, ∀ T : Fin n → Table,
      flag (Function.Injective A) * avg (fun σ : Permutation ↦ G A T σ) ≤
        flag (Function.Injective A) * frozenWorld p G A T + ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
    intro A T
    by_cases hA : Function.Injective A
    · rw [flag_true hA, one_mul, one_mul]
      exact avg_perm_le_frozenJ_profile p hn T hA (G A T) (hG A T)
    · rw [flag_false hA, zero_mul, zero_mul, zero_add]
      exact zero_le
  calc _ ≤ avg fun A : Fin n → Word ↦ avg fun T : Fin n → Table ↦
          (flag (Function.Injective A) * frozenWorld p G A T + ((2 : ℝ≥0∞) ^ 302)⁻¹) :=
        avg_mono fun A ↦ avg_mono fun T ↦ h1 A T
    _ = _ := by simp only [avg_add, avg_const]

/-! ## Each user's honest key at the joint hardware -/

section material

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table) (π : Equiv.Perm (X × Z))
  (y : Fin n → @Round p.params → X) {f : JointKey}

/-- The permutation the honest algorithms of every user see. -/
noncomputable def sigmaJ (f : JointKey) (t : SpongeKeys X Z) : Permutation :=
  letI := p.params
  toKeccak (spongePerm (overwrite (frozenJ (mats p A T) π y f) t) π)

/-- **Consistency of user `i`'s labels at the joint hardware.** -/
theorem consistent_materialJ (hf : Function.Injective (@capJ p.params n (mats p A T) π y f))
    (t : SpongeKeys X Z) (R : Bases) (i : Fin n) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
    GraphCorrectness.Consistent (Wots.keccakTable (withBases (publicH (sigmaJ p A T π y f t)) R))
      (Qrom.Graph.parT (Wots.shakeTable (A i) (T i)) Wots.privSeed) Wots.privSeed
      (lab (material p (A i) (T i)) (y i)) := by
  let _ : Params := p.params
  refine GraphLabels.consistent_of_lab _ _ (material p (A i) (T i)) (y i) _ rfl rfl rfl
    fun s hs ↦ ?_
  rw [GraphLabels.keccakTable_withBases_eq _ R _ (GraphLabels.length_canonical_ne _ _ _ _ _)]
  exact keccakOf_labJ (mats p A T) π y hf t i s (GraphLabels.material_active p (A i) (T i) s hs)

/-- **All public structural data of user `i` are its coordinates' labels.** -/
theorem dataCorrect_materialJ (hf : Function.Injective (@capJ p.params n (mats p A T) π y f))
    (t : SpongeKeys X Z) (R : Bases) (i : Fin n) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
    GraphView.DataCorrect (Wots.keccakTable (withBases (publicH (sigmaJ p A T π y f t)) R))
      (Qrom.Graph.parT (Wots.shakeTable (A i) (T i)) Wots.privSeed) Wots.privSeed
      (GraphView.publicData (lab (material p (A i) (T i)) (y i))) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
  exact GraphView.publicData_correct _ _ _ _ (consistent_materialJ p A T π y hf t R i)
    (GraphLabels.boundary_material p (A i) (T i) (y i))

/-- **User `i`'s disclosed coordinates** are its labels or secrets. -/
theorem coordinatesCorrect_materialJ
    (hf : Function.Injective (@capJ p.params n (mats p A T) π y f)) (t : SpongeKeys X Z)
    (R : Bases) (i : Fin n) :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
    GraphView.CoordinatesCorrect (Wots.keccakTable (withBases (publicH (sigmaJ p A T π y f t)) R))
      (Qrom.Graph.parT (Wots.shakeTable (A i) (T i)) Wots.privSeed) Wots.privSeed
      (HiddenGraph.coordinates (Qrom.Graph.otsT (Wots.shakeTable (A i) (T i)) Wots.privSeed)
        (Qrom.Graph.ftsT (Wots.shakeTable (A i) (T i)) Wots.privSeed)
        (lab (material p (A i) (T i)) (y i))) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
  have h := GraphView.coordinates_correct _ _ _ _ (consistent_materialJ p A T π y hf t R i)
  rwa [Qrom.Graph.otsSecrets_eq, Qrom.Graph.ftsSecrets_eq] at h

/-- **User `i`'s root at the joint hardware is a function of `y i` alone.** -/
theorem root_materialJ (hf : Function.Injective (@capJ p.params n (mats p A T) π y f))
    (t : SpongeKeys X Z) (i : Fin n) :
    Stopped.root p (publicH (sigmaJ p A T π y f t)) (A i) (T i) = GraphLabels.rootBytes p (y i) := by
  let _ : Params := p.params
  set σ := sigmaJ p A T π y f t
  have len := length_withBases (publicH_length σ) Stopped.zeroBases
  have hk := leanSphincs.Quantum.Codec.keygen_seed (Wots.hashesAgree len (A i) (T i)) zeros
  have hroot : Stopped.root p (publicH σ) (A i) (T i) = bytesLE hashBytes
      (QuantumClassification.fixedKeys (Wots.keccakTable (withBases (publicH σ) Stopped.zeroBases))
        (Wots.shakeTable (A i) (T i)) Wots.privSeed).2.root := by
    show (Gen.keygen (hashes (withBases (publicH σ) Stopped.zeroBases) (A i) zeros (T i))
      zeros.toList p.b).run.2.root = _
    rw [hk]
    rfl
  rw [hroot, GraphLabels.fixedKeys_root _ _ _ _ (consistent_materialJ p A T π y hf t
    Stopped.zeroBases i) (GraphLabels.boundary_material p (A i) (T i) (y i))]
  have hl : lab (material p (A i) (T i)) (y i) Qrom.Graph.rootPos =
      out256 (y i (lastR Qrom.Graph.rootPos)) := by
    unfold lab
    rw [GraphLabels.material_active p (A i) (T i) _ Qrom.Graph.active_rootPos]
    rfl
  rw [hl]
  rfl

/-- **User `i`'s public key at the joint hardware**: `A i ‖ root(y i) ‖ surrogate nodes`. -/
theorem honestAt_pkJ (hf : Function.Injective (@capJ p.params n (mats p A T) π y f))
    (t : SpongeKeys X Z) (R : Bases) (i : Fin n) :
    (honestAt p (A i) (T i) R (sigmaJ p A T π y f t)).pk =
      (A i).toList ++ GraphLabels.rootBytes p (y i) ++ (Surrogates.nodes p (T i)).flatten := by
  let _ : Params := p.params
  show (detached p _ (A i) (T i) zeroBases).pk ++ _ = _
  rw [Qrom.Graph.pk_eq p (A i) (T i) (publicH_length _) zeroBases, root_materialJ p A T π y hf t i]

/-- **User `i`'s capped signer at the joint hardware** needs only its coordinates. -/
theorem capped_from_pathsJ (hf : Function.Injective (@capJ p.params n (mats p A T) π y f))
    (t : SpongeKeys X Z) (R : Bases) (i : Fin n) :
    letI := p.params
    let G := publicH (sigmaJ p A T π y f t)
    (capped p G (A i) (T i) R).sign =
      fromLabels p (A i) (T i) R G (lab (material p (A i) (T i)) (y i)) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable (A i) (T i)⟩
  funext m
  rw [capped_sign_eq_graphSign _ _ _ _ _ _ _ (dataCorrect_materialJ p A T π y hf t R i)
    (coordinatesCorrect_materialJ p A T π y hf t R i), graphSign_public]
  rfl

end material

end leanSphincs.QuantumGame.Multi.Qrpm
