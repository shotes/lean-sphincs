module

public import Proof.Quantum.Width.Block
public import Proof.Quantum.Games.HashBridge
public import Proof.Quantum.Games.Public
public import Proof.Quantum.Games.Average

@[expose] public section

/-!
# Arbitrary finite QROM input registers

An adversary of the two-function QROM may query on any finite input register `D`. An injective
classification `r : D ↪ Address ⊕ Extra` routes the points `r x = inl a` to the internal address
register, and answers the rest from two private tables `TH`, `TX` on `Extra`. Each source call
becomes exactly one call of the same port of the internal oracle (`Width.block`): the input
register is never measured, the dummy `|0⟩ ⊗ |+⟩` fills an internal call on an extra point, and
the private answer is XORed into the workspace copy of the response.

* `compiler_correct`: on arbitrary entangled inputs the compiled call is the oracle call of
  `Sum.elim H TH ∘ r` (resp. `Sum.elim X TX ∘ r`), for every `H X TH TX`.
* `win_widen`, `bounded_widen`: per-table equality of the success mass, and preservation of the
  direct and signing budgets (one internal call per source call, no signing change).
  With `romAt_route` (the product law of the tables on `Address ⊕ Extra`) this reduces the game
  on any finite register to the average over private tables of the internal game.
* `narrowWin_eq`: a register embedded into the address space (`ι : D ↪ Address`, e.g. byte
  strings of any width up to 842 padded into the address, `padBytes`, `address_ofFn`) is the
  special case with no extra points.
-/

namespace leanSphincs.QuantumGame.Width

open Quantum Quantum.Routing Quantum.Qrom QuantumBridge
open scoped ENNReal

variable {D Extra : Type} [Fintype D] [DecidableEq D] [Fintype Extra] [DecidableEq Extra]

/-- Split a query by the classification of its input; the response travels with it. -/
def split {Y : Type} (r : D ↪ Address ⊕ Extra) (p : D × Y) : (Address × Y) ⊕ (Extra × Y) :=
  (r p.1).elim (fun a ↦ .inl (a, p.2)) fun e ↦ .inr (e, p.2)

omit [Fintype D] [DecidableEq D] [Fintype Extra] [DecidableEq Extra] in
theorem split_injective {Y : Type} (r : D ↪ Address ⊕ Extra) :
    Function.Injective (split (Y := Y) r) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [split] at h
  rcases hx : r x with a | e <;> rcases hx' : r x' with a' | e' <;>
    simp only [hx, hx', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
  · exact Prod.ext (r.injective (hx.trans (h.1 ▸ hx'.symm))) h.2
  · exact Prod.ext (r.injective (hx.trans (h.1 ▸ hx'.symm))) h.2

omit [Fintype D] [DecidableEq D] [Fintype Extra] [DecidableEq Extra] in
/-- The oracle of the combined table acts as the internal oracle on routed points and as the
private oracle on extra points. -/
theorem split_oracleEquiv {Y : Type} [AddCommGroup Y] (r : D ↪ Address ⊕ Extra)
    (G : Address → Y) (T : Extra → Y) (p : D × Y) :
    split r (oracleEquiv (Sum.elim G T ∘ r) p) = Sum.map (oracleEquiv G) (oracleEquiv T)
      (split r p) := by
  obtain ⟨x, y⟩ := p
  rcases hx : r x with a | e <;>
    simp only [split, oracleEquiv, Equiv.coe_fn_mk, Function.comp_apply, hx, Sum.elim_inl,
      Sum.elim_inr, Sum.map_inl, Sum.map_inr]

/-- The dummy input of an internal call on an extra point. -/
abbrev dummyInput : Address := 0

/-- One internal call per source call, routed by `r`, with private tables `TH`, `TX`. -/
noncomputable def compiler (r : D ↪ Address ⊕ Extra) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) : Compiler (romReg D) (romReg Address) 1 where
  blk
    | false => block (R := romReg Address) (C := romReg D false) (N := Extra × DigestResponse) false (split r) (split_injective r)
        (plus dummyInput) (plus_norm dummyInput) (oracleEquiv TH)
    | true => block (R := romReg Address) (C := romReg D true) (N := Extra × ExpansionResponse) true (split r) (split_injective r)
        (plus dummyInput) (plus_norm dummyInput) (oracleEquiv TX)
  cost
    | false => block_cost ..
    | true => block_cost ..

/-- The routed adversary. -/
noncomputable def widen (r : D ↪ Address ⊕ Extra) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) (a : Adversary (romReg D)) : Adversary (romReg Address) :=
  (compiler r TH TX).compile a

/-- **Exact channel.** Every compiled call is the oracle call of the combined table. -/
theorem compiler_correct (r : D ↪ Address ⊕ Extra) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) :
    ∀ b, (unitaryOracle (romAct H X)).run₂ .instruments ((compiler r TH TX).blk b) =
      (unitaryOracle (romAct (Sum.elim H TH ∘ r) (Sum.elim X TX ∘ r))).step b
  | false => run₂_block (R := romReg Address) (C := romReg D false) (N := Extra × DigestResponse)
      (romAct H X) false (split r) (split_injective r)
      (plus dummyInput) (plus_norm dummyInput) (oracleEquiv TH)
      (oracleEquiv (Sum.elim H TH ∘ r)) (plus_oracleEquiv dummyInput H)
      (split_oracleEquiv r H TH)
  | true => run₂_block (R := romReg Address) (C := romReg D true) (N := Extra × ExpansionResponse)
      (romAct H X) true (split r) (split_injective r)
      (plus dummyInput) (plus_norm dummyInput) (oracleEquiv TX)
      (oracleEquiv (Sum.elim X TX ∘ r)) (plus_oracleEquiv dummyInput X)
      (split_oracleEquiv r X TX)

/-- Per-table equality of the output law. -/
theorem law_widen (r : D ↪ Address ⊕ Extra) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) (h : Honest) (a : Adversary (romReg D)) :
    law (romAct H X) h (widen r TH TX a) =
      law (romAct (Sum.elim H TH ∘ r) (Sum.elim X TX ∘ r)) h a := by
  rw [law, law, widen, Compiler.lawOf_compile, Compiler.oracle_unitary _ (compiler_correct r H X TH TX)]

/-- Per-table equality of the success mass. -/
theorem win_widen (r : D ↪ Address ⊕ Extra) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) (h : Honest) (a : Adversary (romReg D)) :
    win (romAct H X) h (widen r TH TX a) =
      win (romAct (Sum.elim H TH ∘ r) (Sum.elim X TX ∘ r)) h a :=
  Compiler.win_compile _ (compiler_correct r H X TH TX) h a

/-- Routing preserves the direct and signing budgets exactly. -/
theorem bounded_widen (r : D ↪ Address ⊕ Extra) (TH : Extra → DigestResponse)
    (TX : Extra → ExpansionResponse) {a : Adversary (romReg D)} {q s : ℕ} (ha : Bounded a q s) :
    Bounded (widen r TH TX a) q s := by
  have hb := Compiler.bounded (compiler r TH TX) ha
  rwa [one_mul] at hb

/-! ## Narrow registers -/

/-- The game whose adversary queries the internal tables through an embedded register
`ι : D ↪ Address`, e.g. a register of byte strings of some width below 842 padded into the
address. The honest scheme reads the full internal tables. -/
noncomputable def narrowWin (ι : D ↪ Address) (p : Spec.Profile) (a : Adversary (romReg D)) :
    ℝ≥0∞ :=
  avg fun H ↦ avg fun X ↦ avg fun s ↦
    win (romAct (H ∘ ι) (X ∘ ι)) (honest p s (romHashes address H X)) a

/-- Padding into the address register: route by `inl ∘ ι` with no extra points. -/
def pad (ι : D ↪ Address) : D ↪ Address ⊕ Empty :=
  ι.trans (Function.Embedding.inl)

/-- **Narrow game.** Padding a narrow register into the address register is exact. -/
theorem narrowWin_eq (ι : D ↪ Address) (p : Spec.Profile) (a : Adversary (romReg D)) :
    narrowWin ι p a = romWin p (widen (pad ι) Empty.elim Empty.elim a) := by
  simp only [narrowWin, romWin, romAt, hashScheme_eq]
  refine avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ ?_
  have e (Y : Type) (G : Address → Y) (T : Empty → Y) : Sum.elim G T ∘ pad ι = G ∘ ι := rfl
  rw [win_widen, e, e]

/-- Byte strings of a fixed width `w ≤ 842`, padded with zero bytes into the address register
with their length. -/
def padBytes (w : ℕ) (hw : w ≤ 842) : (Fin w → ZMod 256) ↪ Address where
  toFun x := ((w : ZMod 843), fun i ↦ if h : (i : ℕ) < w then x ⟨i, h⟩ else 0)
  inj' x y h := by
    funext i
    have := congrFun (congrArg Prod.snd h) ⟨i, by omega⟩
    simpa only [i.isLt, dite_true] using this

/-- The padded register of width `w` addresses exactly the byte strings of length `w`. -/
theorem address_ofFn {w : ℕ} (hw : w ≤ 842) (b : Fin w → UInt8) :
    address (List.ofFn b) = padBytes w hw fun i ↦ ((b i).toNat : ZMod 256) := by
  change address _ = ((w : ZMod 843),
    fun i : Fin 842 ↦ if h : (i : ℕ) < w then (((b ⟨i, h⟩).toNat : ℕ) : ZMod 256) else 0)
  refine Prod.ext (by simp [address]) (funext fun i ↦ ?_)
  simp only [address, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp

theorem narrowWin_le {ι : D ↪ Address} {p : Spec.Profile} {q s : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ b : Adversary (romReg Address), Bounded b q s → romWin p b ≤ ε)
    {a : Adversary (romReg D)} (ha : Bounded a q s) : narrowWin ι p a ≤ ε := by
  rw [narrowWin_eq]
  exact hε _ (bounded_widen _ _ _ ha)

end leanSphincs.QuantumGame.Width
