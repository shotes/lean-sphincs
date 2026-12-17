module

public import Proof.Qrpm.Assembly.ShadowGraph
public import Proof.Qrpm.Assembly.GraphSurrogate

@[expose] public section

/-!
# Shadow hits of the verifier's held inputs

The judge reads the verifier's byte calls under the functions `overwrite (frozen M π y f) t` of
the shadow world, held in `union (frozen M π y f) E`. Here, for the shadow event at any register
`F'` over live databases `D` whose union extends it (`ExtendsAll`; e.g. the static overlay
`hwView (frozen M π y f) A` at `E = hwView A D`, `extendsAll_overlay`), with any structural target
`structTgt` containing the graph's targets `graphTgt M y`, and any coverage tails `covTail`:

* `shadow_of_graphHit`: an input at the address of `s` with a payload of `s`'s length, whose reads
  the shadow union holds and whose truncated output is the label's, is a shadow hit, or it is the
  canonical input and the last coordinate of `s` meets the label's 160 bits.
* `false_of_rowsMissing`: the canonical input of `s` is never physically held when the physical
  register misses a frozen row of `s` (`RowsMissing`).
* `shadow_of_cover`: a digest input whose reads the shadow union holds, at a coverage tail, with a
  landed covered output, is a shadow hit.

The hits are positive witnesses (`ShadowHit`): a tail of the shadow union reaching its structural
target, or a digest tail reaching a landed covered rate, recorded with the tail itself
(`hit_of_graphHit`, `hit_of_cover`). `ShadowHit.mem_shadowBad` puts a witness in the shadow event at
any grade bound of the register; length-indexed events read the tail's length off the witness.
-/

namespace leanSphincs.QuantumGame.Qrpm.Shadow

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths Event GraphTarget GraphLabels

/-- The static overlay over the live databases is the frozen register over the static overlay over
the live databases. -/
theorem union_hwView_assoc {X Z : Type} (F A D : DbReg X Z) :
    union (hwView F A) D = union F (hwView A D) := by
  unfold union hwView
  simp only [Option.or_assoc]

/-- A database holding every read of the blocks of `x` holds the tail of `x` reaching its hash. -/
theorem reaches_of_heldBy {π : Equiv.Perm (X × Z)} {U : Dbs X Z} (t : SpongeKeys X Z)
    {x : List UInt8} (hread : ∀ e ∈ spongeReads π t.1 t.2.1 t.2.2 (blocks x), e.HeldBy U)
    {Y : Type} (out : X → Y) :
    Reaches π U out (absorbTail (spongePerm t π) (blocks x))
      (out (spongeHash (spongePerm t π) (blocks x))) := by
  obtain ⟨h, k, k'⟩ := t
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [length_blocks]; omega)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  exact reaches_of_agrees π h k k' hnil hag (hh hnil)

/-- **The static overlay extends the frozen register over the static cells.** -/
theorem extendsAll_overlay {X Z : Type} (F A D : DbReg X Z) :
    ExtendsAll (union (hwView F A) D) (union F (hwView A D)) := by
  rw [union_hwView_assoc]
  exact ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩

theorem absorbTail_single (φ : Equiv.Perm (X × Z)) (b : X) : absorbTail φ [b] = [b] := by
  simp [absorbTail]

variable [Params] {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey}
  {Mem : Type} {N : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

variable (π) in
/-- **A shadow hit** of the register `F'` over the live databases `D` at memory `m`: a tail of the
union reaching its structural target, or a digest tail reaching a landed rate whose kept view is
covered by `d`. -/
def ShadowHit (F' : Hw X Z)
    (structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160))
    (covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool)
    (d : Multiset Security.ForsPrice.View) (D : DbReg X Z) (m : Mem) : Prop :=
  (∃ tl v, structTgt F' m tl = some v ∧ Reaches π (union F' D) truncate160 tl v) ∨
    ∃ tl x, covTail F' m tl = true ∧ Reaches π (union F' D) id tl x ∧
      (Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
        Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d)

/-- **A shadow hit is in the shadow event** of a register of grade at most `N`. -/
theorem ShadowHit.mem_shadowBad {F' : Hw X Z} {D : DbReg X Z} {m : Mem}
    (h : ShadowHit π F' structTgt covTail d D m) (hN : dbGrade F' ≤ N) (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F' structTgt covTail d := by
  rw [mem_shadowBad_iff]
  rcases h with ⟨tl, v, ht, hr⟩ | ⟨tl, x, ht, hr, hx⟩
  · exact mem_qrpmBad_of_struct hN ht hr
  · exact mem_qrpmBad_of_cov hN ht hr hx

/-- **A structural hit read in the shadow union is a shadow hit** of the overlay, or the canonical
input meeting its label at the last coordinate. -/
theorem hit_of_graphHit (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    {F' : Hw X Z} {E D : DbReg X Z} (hU : ExtendsAll (union F' D) (union (frozen M π y f) E))
    {m : Mem} (hst : ∀ t v, graphTgt M y t = some v → structTgt F' m t = some v)
    {P : PublicParameter} {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)),
      e.HeldBy (union (frozen M π y f) E))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    ShadowHit π F' structTgt covTail d D m ∨
      (tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y) ∧
        truncate160 (y (lastR s)) = tgt160 (lab M y s)) := by
  rw [keccakOf_toKeccak] at hhit
  by_cases hc : tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y)
  · refine .inr ⟨hc, ?_⟩
    rw [hc] at hhit
    have e := spongeHash_bl M π (overwrite (frozen M π y f) t).2.1
      (overwrite (frozen M π y f) t).2.2 (overwrite (frozen M π y f) t).1 s
    rw [GraphLabels.tab_overwrite M π y hf t] at e
    exact truncate160_eq_tgt160 (x := y (lastR s)) (by rw [← e]; exact hhit)
  · left
    obtain ⟨tl, v, ht, hr⟩ := reaches_graphTgt (GraphLabels.tab_overwrite M π y hf t) hpl
      (blocks_ne_bl hpl hc) hread hhit
    exact .inl ⟨tl, v, hst _ _ ht, hr.mono hU⟩

/-- **A structural hit read in the shadow union is a shadow hit** of the overlay, or the canonical
input meeting its label at the last coordinate. -/
theorem shadow_of_graphHit (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    {F' : Hw X Z} {E D : DbReg X Z} (hU : ExtendsAll (union F' D) (union (frozen M π y f) E))
    {m : Mem} (hN : dbGrade F' ≤ N)
    (hst : ∀ t v, graphTgt M y t = some v → structTgt F' m t = some v)
    {P : PublicParameter} {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)),
      e.HeldBy (union (frozen M π y f) E))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F' structTgt covTail d ∨
      (tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y) ∧
        truncate160 (y (lastR s)) = tgt160 (lab M y s)) :=
  (hit_of_graphHit hf t hU hst hpl hread hhit).imp_left fun h ↦ h.mem_shadowBad hN W'

/-- **The canonical input of `s` is not physically held** when the physical register `W ⊆ F` misses
a frozen row of `s`, the live databases free on the hidden rows. -/
theorem false_of_rowsMissing (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    {W E : DbReg X Z} (hs : Sub W (frozen M π y f)) (hc : NoContact (frozen M π y f) W E)
    {s : Position} (hmiss : RowsMissing M π y f W s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (canonicalGraphInput M.P M.ots M.fts s (lab M y))), e.HeldBy (union W E)) :
    False := by
  have hr := reaches_of_heldBy (overwrite (frozen M π y f) t) hread id
  change Reaches π (union W E) id (absorbTail _ (bl M y s)) _ at hr
  rw [show absorbTail (spongePerm (overwrite (frozen M π y f) t) π) (bl M y s) = honTail M y s
    from absorbTail_bl M (GraphLabels.tab_overwrite M π y hf t) s] at hr
  exact not_reaches_honTail_of_missing hf hs hc hmiss id _ hr

/-- **A covered digest tail read in the shadow union is a shadow hit** of the overlay. -/
theorem hit_of_cover (t : SpongeKeys X Z) {F F' : Hw X Z} {E D : DbReg X Z}
    (hU : ExtendsAll (union F' D) (union F E)) {m : Mem} {x : List UInt8}
    (hx1 : (blocks x).length = 1) (hcov : covTail F' m (blocks x) = true)
    (hread : ∀ e ∈ spongeReads π t.1 t.2.1 t.2.2 (blocks x), e.HeldBy (union F E))
    (hland : Landed (leanSphincs.Quantum.Fibers.rateView (spongeHash (spongePerm t π) (blocks x))).1 ∧
      Security.ForsPrice.CoverAll
        (leanSphincs.Quantum.Fibers.rateKept (spongeHash (spongePerm t π) (blocks x))) d) :
    ShadowHit π F' structTgt covTail d D m := by
  have hr := reaches_of_heldBy t hread id
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hx1
  rw [hb, absorbTail_single] at hr
  rw [← hb] at hr
  exact .inr ⟨_, _, hcov, hr.mono hU, hland⟩

/-- **A covered digest tail read in the shadow union is a shadow hit** of the overlay. -/
theorem shadow_of_cover (t : SpongeKeys X Z) {F F' : Hw X Z} {E D : DbReg X Z}
    (hU : ExtendsAll (union F' D) (union F E)) {m : Mem}
    (hN : dbGrade F' ≤ N) {x : List UInt8} (hx1 : (blocks x).length = 1)
    (hcov : covTail F' m (blocks x) = true)
    (hread : ∀ e ∈ spongeReads π t.1 t.2.1 t.2.2 (blocks x), e.HeldBy (union F E))
    (hland : Landed (leanSphincs.Quantum.Fibers.rateView (spongeHash (spongePerm t π) (blocks x))).1 ∧
      Security.ForsPrice.CoverAll
        (leanSphincs.Quantum.Fibers.rateKept (spongeHash (spongePerm t π) (blocks x))) d)
    (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F' structTgt covTail d :=
  (hit_of_cover (structTgt := structTgt) t hU hx1 hcov hread hland).mem_shadowBad hN W'

end leanSphincs.QuantumGame.Qrpm.Shadow

end
