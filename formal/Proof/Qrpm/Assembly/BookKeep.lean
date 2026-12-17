module

public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrom.Assembly.KeepBook

@[expose] public section

/-!
# Supports kept by local operations and sponge calls

Low-level support facts for the book of `BookAccount`, on the comparison runtime `runtimeR m₀`:

* `KeepsD ρ σ`: every decompressed support of `ρ` is one of `σ`. Framed local instruments
  (`keepsD_prim`) and sponge calls (`keepsD_sponge`) keep every decompressed support.
* From `KeepsD`: every support blind to the databases (`supp_of_keepsD`), the fixed triple sector
  `Inv3` (`inv3_of_keepsD`).
* The grade: kept by a framed instrument (`graded_prim`), raised by one by a sponge call
  (`graded_sponge`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (m₀ : Finset (@Joint.Coord p.params) × M) {A B : QReg}

/-- Every decompressed support of `ρ` is one of `σ`. -/
def KeepsD (ρ : SubState (A × Store p M)) (σ : SubState (B × Store p M)) : Prop :=
  ∀ G : Set (Store p M), DSupp G ρ.matrix → DSupp G σ.matrix

/-- **A framed local instrument keeps every decompressed support.** -/
theorem keepsD_prim (o : LocalSig.instruments.{0}.Op A) (ρ : SubState (A × Store p M))
    (b : LocalSig.instruments.Outcome o) :
    KeepsD p (A := A) (B := LocalSig.instruments.next o b) ρ
      (((LocalSig.Interp.instruments o).frame (QReg.of (Store p M))).post ρ b) :=
  fun _ h ↦ Qrom.Assembly.Trial.dsupp_dframe _ b h

/-- **A sponge call keeps every decompressed support.** -/
theorem keepsD_sponge (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E)
    (ρ : SubState (A × Store p M)) :
    KeepsD p (B := QReg.of (spongeIn X Z i × E)) ρ (Cut.accessed m₀ i E e ρ) :=
  fun G h ↦ Qrom.Assembly.Trial.dsupp_post_sponge m₀ G i E e () h

variable {p}

/-- **Supports blind to the databases are kept.** -/
theorem supp_of_keepsD {ρ : SubState (A × Store p M)} {σ : SubState (B × Store p M)}
    (h : KeepsD p ρ σ) {Q : Set (Store p M)} (hQ : ∀ s s', s.2 = s'.2 → s ∈ Q → s' ∈ Q)
    (hρ : Supp Q ρ.matrix) : Supp Q σ.matrix :=
  (Qrom.Assembly.Trial.dsupp_iff_supp hQ _).mp
    (h _ ((Qrom.Assembly.Trial.dsupp_iff_supp hQ _).mpr hρ))

/-- **Supports reading only the hardwired cells are kept.** -/
theorem supp_hw_of_keepsD {ρ : SubState (A × Store p M)} {σ : SubState (B × Store p M)}
    (h : KeepsD p ρ σ) {Q : Set (Store p M)} (hQ : ∀ s s', s.2.1 = s'.2.1 → s ∈ Q → s' ∈ Q)
    (hρ : Supp Q ρ.matrix) : Supp Q σ.matrix :=
  supp_of_keepsD h (fun s s' e ↦ hQ s s' (congrArg Prod.fst e)) hρ

/-- **The fixed triple sector is kept.** -/
theorem inv3_of_keepsD {ρ : SubState (A × Store p M)} {σ : SubState (B × Store p M)}
    (h : KeepsD p ρ σ) (Bt : Triple.Registry X Z) (t : (Z → X) × (X → Z) × (X → Z))
    (hρ : Inv3 Bt t ρ.matrix) : Inv3 Bt t σ.matrix := by
  refine ⟨?_, supp_hw_of_keepsD h (Q := {s | OffW Bt s.2.1})
    (fun s s' e hs ↦ show OffW Bt s'.2.1 from e ▸ hs) hρ.2⟩
  have hd : DSupp (Triple.secSet3 _ Bt t) ρ.matrix :=
    (Qrom.Assembly.Trial.ecut_eq_iff _ ρ).mp (SubState.ext hρ.1)
  exact congrArg SubState.matrix
    ((Qrom.Assembly.Trial.ecut_eq_iff (Triple.secSet3 _ Bt t) σ).mpr (h _ hd))

variable (p)

/-- **A framed local instrument keeps the grade.** -/
theorem graded_prim (o : LocalSig.instruments.{0}.Op A) {ρ : SubState (A × Store p M)}
    (b : LocalSig.instruments.Outcome o) {n : ℕ}
    (h : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.Graded π p (material p P T) y f n (B := LocalSig.instruments.next o b)
      (((LocalSig.Interp.instruments o).frame (QReg.of (Store p M))).post ρ b) := by
  let _ := p.params
  unfold Trial.Graded at h ⊢
  rw [DSubInstrument.matrix_post]
  erw [DSubInstrument.branch_frame_apply]
  exact h.amplify_snd (q := fun s : Store p M ↦ grade π (material p P T) y f s) _

/-- **A sponge call raises the grade by at most one.** -/
theorem graded_sponge (i : SpongePort) (E : QReg) (e : A ≃ spongeIn X Z i × E)
    {ρ : SubState (A × Store p M)} {n : ℕ} (h : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.Graded π p (material p P T) y f (n + 1) (B := QReg.of (spongeIn X Z i × E))
      (Cut.accessed m₀ i E e ρ) := by
  let _ := p.params
  unfold Trial.Graded at h ⊢
  exact Room.query_grade p (material p P T) π y f m₀ (.inl (.inl (.inl i))) E e () h

end leanSphincs.QuantumGame.Qrpm.Book
