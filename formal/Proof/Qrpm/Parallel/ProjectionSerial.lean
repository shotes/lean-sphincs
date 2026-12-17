module

public import Proof.Qrpm.Parallel.Projection
public import Proof.Qrpm.Parallel.SparseLines
public import Proof.Quantum.Parallel.Serial
public import Proof.Qrpm.Parallel.Window
public import Proof.Qrpm.Parallel.Contact

@[expose] public section

/-!
# The frozen game of a serialized parallel adversary

At `b = serial P a`, with `W = P q` scalar calls: the cut estimate `S = scanAmp p P q` on good
worlds (`window_pruned`, `contact_gentle`), the uncut contact `(6 W + Kp) u`, the grouped
comparison at `groupedRow`, sparse lines (`avg_permGood_not_sparseLines`) and the Book
price `bookPrice p P q` on every `SplitUsable` sector give

`√frozen ≤ bookRow + unusableRow + contactRow + windowRow + groupedRow + projectionRow`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

/-- The cut credit of `W = P q` scalar calls is the ledger's `S`. -/
theorem scanCredit_root (p : Profile) (P q : ℕ) :
    scanCredit p (P*q) ^ (2⁻¹ : ℝ) = scanAmp p P q := by
  unfold scanCredit scanAmp
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (us : Req → Mark M)
  (uv : F → GraphKey.Mark M) (m : M)

/-- **The frozen game at `serial P a`** from the grouped comparison at `groupedRow` and the sector
assumption at the Book price. -/
theorem frozen_root_le_sectors {P q : ℕ} {a : Parallel.Adversary P Ports}
    (ha : Parallel.Bounded a q p.limit)
    (hh : ∀ Pw π R, avg (Joint.restricted π p Pw R us uv m (Parallel.serial P a)) ≤
      (avg (Joint.bare π p Pw R us uv m (Parallel.serial P a)) ^ (2⁻¹ : ℝ) + groupedRow p P q)^2)
    (hs : ∀ π Pw T y f,
      SplitSectors π p Pw T y f us uv m (Parallel.serial P a) (bookPrice p P q)) :
    avg (Load.frozenWin p (Parallel.serial P a)) ^ (2⁻¹ : ℝ) ≤
      bookRow p P q + unusableRow + contactRow p P q + windowRow p P q + groupedRow p P q +
        projectionRow p := by
  have hb := Parallel.bounded_serial ha
  have hS := scanCredit_root p P q
  let C := ((6 * ((P * q : ℕ) : ℝ≥0∞) + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)
  have hp := splitWin_le p us uv m (Parallel.serial P a) (C := C)
    (fun π Pw T y f h ↦ (contact_gentle π p Pw T y f us uv m h hb).trans_eq (by rw [hS])) hs
    (Compare.root_mono (avg_uncutContact_le_work p us uv m _ hb))
    Short.avg_permGood_not_sparseLines
  have hf := frozen_le_split p us uv m (Parallel.serial P a)
    (fun π Pw T y f h ↦ (window_pruned π p Pw T y f us uv m h hb).trans_eq (by rw [hS]))
    hh hp
  rw [add_assoc _ ((2 : ℝ≥0∞)^68)⁻¹] at hf
  have h1 : ((C + scanAmp p P q)^2 + (bookPrice p P q + (((2 : ℝ≥0∞)^61)⁻¹ + (2^1856)⁻¹))) ^
      (2⁻¹ : ℝ) ≤ C + scanAmp p P q + (bookRow p P q + unusableRow) := by
    refine (Curves.root_sq_add_le _ _).trans (add_le_add le_rfl ((Curves.root_add_le _ _).trans ?_))
    rw [bookPrice, Grades.rpow_inv_two_sq]
    rfl
  calc
    _ ≤ _ := (Compare.root_mono hf).trans (Curves.root_sq_add_le _ _)
    _ ≤ (C + scanAmp p P q + (bookRow p P q + unusableRow)) + scanAmp p P q + (2^46)⁻¹ +
        groupedRow p P q + projectionRow p := by
      gcongr
      rfl
    _ = _ := by
      unfold contactRow windowRow
      ring

/-- **The frozen game at `serial P a` from the Book play** at the Book price, for the
memory-keeping marks. -/
theorem frozen_root_le_play_of {P q : ℕ} {a : Parallel.Adversary P Ports}
    (ha : Parallel.Bounded a q p.limit)
    (hh : ∀ Pw π R, avg (Joint.restricted π p Pw R keepUs keepUv () (Parallel.serial P a)) ≤
      (avg (Joint.bare π p Pw R keepUs keepUv () (Parallel.serial P a)) ^ (2⁻¹ : ℝ) +
        groupedRow p P q)^2)
    (hplay : SplitPlay p (Parallel.serial P a) (bookPrice p P q)) :
    avg (Load.frozenWin p (Parallel.serial P a)) ^ (2⁻¹ : ℝ) ≤
      bookRow p P q + unusableRow + contactRow p P q + windowRow p P q + groupedRow p P q +
        projectionRow p :=
  frozen_root_le_sectors p keepUs keepUv () ha hh fun π Pw T y f ↦
    splitSectors_of_play p _ hplay π Pw T y f

end leanSphincs.QuantumGame.Parallel.Qrpm
