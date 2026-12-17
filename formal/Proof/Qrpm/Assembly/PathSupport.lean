module

public import Proof.Qrpm.Assembly.PathReady
public import Proof.Qrpm.Assembly.JointCoords

@[expose] public section

/-!
# Guarded ledgers at every observed query of the programmed runtime

`programmed_safe` and `Support.safe_initial` give, for every world `w`, that every sponge or read
query of `realizeT w (programmed ..)` under `runtimeR` sees only guarded ledgers
(`programmed_guarded`). On a guarded ledger, a cell present in `frozen` but not hardwired has a
witness round for its address, whose path is a single block with an undisclosed private input
(`Lone`; `guarded_k`, `guarded_k'`, `guarded_h`, `programmed_witnessed`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Kronecker Classical

section lone

variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Paths.Round → X) (f : JointKey)
  (hsb : shakeBytes = 20480)

/-- The round's path is a single block with an undisclosed private input: the location of its
secret or the last round of its only, active, child. -/
def Lone (d : Ledger) (r : Paths.Round) : Prop :=
  nBlk r.1.1 = 1 ∧ ((∃ c, Qrom.Assembly.Chunks.locOf hsb r.1.1 = some c ∧ Sum.inr c ∉ d.2) ∨
    ∃ c, r.1.1.children = [c] ∧ active c ∧ Sum.inl (Sum.inl (lastR c)) ∉ d.2)

/-- Every frozen cell missing from the ledger has a lone witness round for its address. -/
def Witnessed (d : Ledger) : Prop :=
  (∀ x, ((frozen mat π y f).2.1 x).isSome → d.1.2.1 x = none →
    ∃ r, xp mat y r = x ∧ Lone hsb d r) ∧
  (∀ x, ((frozen mat π y f).2.2 x).isSome → d.1.2.2 x = none →
    ∃ r, (midAt mat π y f r).1 = x ∧ Lone hsb d r) ∧
  (∀ z, ((frozen mat π y f).1 z).isSome → d.1.1 z = none →
    ∃ r, capAt mat π y f r = z ∧ Lone hsb d r)

variable {π mat y f hsb} {d : Ledger}

theorem guarded_k (hg : guarded π mat y f hsb d) {x : X} (hx : ((frozen mat π y f).2.1 x).isSome)
    (hd : d.1.2.1 x = none) : ∃ r, xp mat y r = x ∧ Lone hsb d r := by
  obtain ⟨r, rfl⟩ := (frozen_k_isSome mat π y f x).mp hx
  exact ⟨r, rfl, hg r fun h ↦ h.1 hd⟩

theorem guarded_k' (hg : guarded π mat y f hsb d) {x : X}
    (hx : ((frozen mat π y f).2.2 x).isSome) (hd : d.1.2.2 x = none) :
    ∃ r, (midAt mat π y f r).1 = x ∧ Lone hsb d r := by
  obtain ⟨r, rfl⟩ := (frozen_k'_isSome mat π y f x).mp hx
  exact ⟨r, rfl, hg r fun h ↦ h.2.1 hd⟩

theorem guarded_h (hg : guarded π mat y f hsb d) {z : Z} (hz : ((frozen mat π y f).1 z).isSome)
    (hd : d.1.1 z = none) : ∃ r, capAt mat π y f r = z ∧ Lone hsb d r := by
  obtain ⟨r, rfl⟩ := (frozen_h_isSome mat π y f z).mp hz
  exact ⟨r, rfl, hg r fun h ↦ h.2.2 hd⟩

theorem guarded_witnessed (hg : guarded π mat y f hsb d) : Witnessed π mat y f hsb d :=
  ⟨fun _ hx hd ↦ guarded_k hg hx hd, fun _ hx hd ↦ guarded_k' hg hx hd,
    fun _ hz hd ↦ guarded_h hg hz hd⟩

end lone

open Qrom.Assembly.Chunks (shakeBytes_profile)

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (b : Adversary Ports) (m : M)

/-- **Guarded at every observed query**: every sponge and read query of the programmed run of a
world, from the empty structural hardwire, sees only guarded ledgers. -/
theorem programmed_guarded (w : @World p.params) (σ : Matrix U U ℂ) :
    letI := p.params
    (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).ForallQueries .instruments
      (fun i _ ρ ↦ Support.observe i → ∀ a,
        ¬ guarded π (material p P (table w)) (ys w) (fs w) (shakeBytes_profile p)
          (Support.proj a.1.2) → ρ a a = 0)
      (realizeT w (programmed π p P R us uv b))
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix) := by
  let _ := p.params
  have h := programmed_safe π p P (table w) R us uv b (ys w) (fs w)
  rw [assign_world] at h
  exact Support.safe_initial (∅, m) h Support.observe (fun _ h ↦ h) σ

/-- **Witness rounds at every observed query**: on every operator presented to a sponge or read
query with a nonzero diagonal entry, each frozen cell not yet hardwired has a lone witness round
for its address. -/
theorem programmed_witnessed (w : @World p.params) (σ : Matrix U U ℂ) :
    letI := p.params
    (runtimeR ((∅ : Finset Paths.Joint.Coord), m)).ForallQueries .instruments
      (fun i _ ρ ↦ Support.observe i → ∀ a, ρ a a ≠ 0 →
        Witnessed π (material p P (table w)) (ys w) (fs w) (shakeBytes_profile p)
          (Support.proj a.1.2))
      (realizeT w (programmed π p P R us uv b))
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) ((∅ : Finset Paths.Joint.Coord), m)).init.matrix) := by
  let _ := p.params
  refine (programmed_guarded π p P R us uv b m w σ).mono _ fun i E ρ h hi a ha ↦ ?_
  exact guarded_witnessed (Classical.byContradiction fun hn ↦ ha (h hi a hn))

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
