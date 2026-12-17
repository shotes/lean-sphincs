module

public import Proof.Qrpm.Assembly.Single

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Mass

open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

variable {X Z Lab γ S M : Type} [Fintype Lab] [DecidableEq Lab] [DecidableEq X] [DecidableEq Z]
  [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]

/-- Unlike a full path, a missing cell need not determine the other masks of
that path. Charge only the undisclosed source witnessing this particular cell. -/
noncomputable def singleSources (cells : LabCells X Z Lab γ) (src : Lab → S)
    (bad : Lab → (s : S) → Finset (D s)) (good : γ → Prop) [DecidablePred good]
    (ctx : ((s : S) → D s) → γ) (hctx : ∀ l w (x : D (src l)), ctx (Function.update w (src l) x) = ctx w)
    (hi : ∀ g, good g → Function.Injective (cells.capZ g) ∧ Function.Injective (cells.blkX g) ∧
      Function.Injective (cells.rateX g))
    (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X)
    (hz : ∀ w z r, inv w r → z ∈ H w → r.2.1.1 z = none → good (ctx w) ∧
      ∃ l, cells.capZ (ctx w) l = z ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (hx : ∀ w x r, inv w r → x ∈ K w → r.2.1.2.1 x = none → good (ctx w) ∧
      ∃ l, cells.blkX (ctx w) l = x ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (hx' : ∀ w x r, inv w r → x ∈ K' w → r.2.1.2.2 x = none → good (ctx w) ∧
      ∃ l, cells.rateX (ctx w) l = x ∧ src l ∉ r.2.2.1 ∧ w (src l) ∈ bad l (src l))
    (β : ℝ≥0∞) (hβ : ∀ l s, ((bad l s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ β) :
    Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' β := by
  let tags := fun l ↦ ({src l} : Finset S)
  have hu : ∀ l s w (x : D s), s ∈ tags l → ctx (Function.update w s x) = ctx w := by
    intro l s w x hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact hctx l w x
  have hb : ∀ l, ∑ s ∈ tags l, ((bad l s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ β :=
    fun l ↦ by rw [show tags l = {src l} from rfl, Finset.sum_singleton]; exact hβ _ _
  refine { sh := fun _ _ ↦ Finset.univ, sk := fun _ _ ↦ Finset.univ, sk' := fun _ _ ↦ Finset.univ
           Fh := fun z _ ↦ cellSrc tags bad good ctx cells.capZ z
           Fk := fun x _ ↦ cellSrc tags bad good ctx cells.blkX x
           Fk' := fun x _ ↦ cellSrc tags bad good ctx cells.rateX x
           hFh := fun z _ ↦ cellSrc_update tags bad good ctx cells.capZ hu z
           hFk := fun x _ ↦ cellSrc_update tags bad good ctx cells.blkX hu x
           hFk' := fun x _ ↦ cellSrc_update tags bad good ctx cells.rateX hu x
           hh := ?_, hk := ?_, hk' := ?_, hκh := ?_, hκk := ?_, hκk' := ?_ }
  · intro w z r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hz w z r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.capZ hg hl
      (Finset.mem_singleton_self _) hm⟩
  · intro w x r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hx w x r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.blkX hg hl
      (Finset.mem_singleton_self _) hm⟩
  · intro w x r h hc hn
    obtain ⟨hg,l,hl,ha,hm⟩ := hx' w x r h hc hn
    exact ⟨_, Finset.mem_univ _, ha, mem_cellSrc tags bad good ctx cells.rateX hg hl
      (Finset.mem_singleton_self _) hm⟩
  · exact fun z _ w ↦ (sum_cellSrc_le tags bad good ctx cells.capZ 1
      (fun g hg ↦ card_filter_le_one_of_injective (hi g hg).1) β hb z w).trans_eq (by simp)
  · exact fun x _ w ↦ (sum_cellSrc_le tags bad good ctx cells.blkX 1
      (fun g hg ↦ card_filter_le_one_of_injective (hi g hg).2.1) β hb x w).trans_eq (by simp)
  · exact fun x _ w ↦ (sum_cellSrc_le tags bad good ctx cells.rateX 1
      (fun g hg ↦ card_filter_le_one_of_injective (hi g hg).2.2) β hb x w).trans_eq (by simp)

end leanSphincs.QuantumGame.Qrpm.Mass
