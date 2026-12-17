module

public import Proof.Quantum.Stopped.Scan
public import Proof.Quantum.Truncation.Agreement
public import Proof.Scheme.Domains

@[expose] public section

/-!
# The typed digest window

The randomizer scan of the typed signer (over `[Params]`) reads the window of digest inputs
`messageDigestInput P root m (R + i)`, `i < L`, from a supplied base, with the landing test
`digestLands y = decide (Landed (blockIndex y))` and the read `hashRead f` of a fixed Keccak-256
table. Windows of different messages are disjoint, whatever the starts, the lengths and the keys,
and a window of at most `2^160` cells has no repeat. `ConcreteSign.lean` identifies the scan with
`grindR` on this window.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Stopped

open Concrete Seeded

/-- The accepted cell of a window is its first hitting offset. -/
theorem accepted_grindR_window {D Y : Type} (hit : Y → Bool) (read : D → Y) (addr : Base → D)
    (b : Base) (L : ℕ) :
    accepted hit (grindR hit read (window addr b L)) =
      ((List.range L).find? fun i ↦ hit (read (addr (b + BitVec.ofNat 160 i)))).map
        fun i ↦ (addr (b + BitVec.ofNat 160 i), read (addr (b + BitVec.ofNat 160 i))) := by
  rw [accepted_grindR, window, List.find?_map, Option.map_map]
  rfl

variable [Params]

/-- A base as a typed randomizer (`8 n = 160`). -/
def toRand (b : Base) : Randomness := b.cast digestBits_eq.symm

/-- A typed randomizer as a base. -/
def ofRand (r : Randomness) : Base := r.cast digestBits_eq

@[simp] theorem toRand_ofRand (r : Randomness) : toRand (ofRand r) = r := by
  simp [toRand, ofRand]

@[simp] theorem ofRand_toRand (b : Base) : ofRand (toRand b) = b := by
  simp [toRand, ofRand]

theorem toRand_injective : Function.Injective toRand := fun b b' h ↦ by
  rw [← ofRand_toRand b, h, ofRand_toRand]

theorem toRand_add_ofNat (b : Base) (i : ℕ) :
    toRand (b + BitVec.ofNat 160 i) = toRand b + BitVec.ofNat digestBits i := by
  have key : ∀ {w : ℕ} (h : 160 = w),
      (b + BitVec.ofNat 160 i).cast h = b.cast h + BitVec.ofNat w i := by
    intro w h
    subst h
    simp
  exact key _

/-- The digest input of the randomizer at a base. -/
def digestAddr (parameter : PublicParameter) (root : Digest) (message : Message) (b : Base) :
    HashInput :=
  messageDigestInput parameter root message (toRand b)

/-- The landing test of a digest call: its index is a kept instance. -/
def digestLands (y : HashOutput) : Bool := decide (Landed (blockIndex y))

/-- The read of a fixed Keccak-256 table, as a non-dependent function. -/
abbrev hashRead (f : QueryImpl HashSpec Id) (x : HashInput) : HashOutput := f x

theorem digestAddr_injective {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} {b b' : Base}
    (h : digestAddr parameter root message b = digestAddr parameter' root' message' b') :
    parameter = parameter' ∧ root = root' ∧ message = message' ∧ b = b' := by
  obtain ⟨hp, hr, hm, hb⟩ := Security.messageDigestInput_injective h
  exact ⟨hp, hr, hm, toRand_injective hb⟩

/-- **Disjoint windows.** The windows of two different messages share no digest input, whatever
their keys, starts and lengths. -/
theorem window_disjoint {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} (hne : message ≠ message') (b b' : Base) (L L' : ℕ) :
    (window (digestAddr parameter root message) b L).Disjoint
      (window (digestAddr parameter' root' message') b' L') := by
  intro x hx hx'
  simp only [window, List.mem_map] at hx hx'
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, hj⟩ := hx'
  exact hne (digestAddr_injective hj).2.2.1.symm

/-- The transcripts of the stopped scans of two different messages visit disjoint cells. -/
theorem grindR_disjoint {Y : Type} (hit hit' : Y → Bool) (read read' : HashInput → Y)
    {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} (hne : message ≠ message') (b b' : Base) (L L' : ℕ) :
    ((grindR hit read (window (digestAddr parameter root message) b L)).map Prod.fst).Disjoint
      ((grindR hit' read' (window (digestAddr parameter' root' message') b' L')).map Prod.fst) :=
  fun _ hx hx' ↦ window_disjoint hne b b' L L' ((keys_grindR_prefix hit read _).subset hx)
    ((keys_grindR_prefix hit' read' _).subset hx')

/-- A digest window of at most `2^160` randomizers repeats no input. -/
theorem digestWindow_nodup (parameter : PublicParameter) (root : Digest) (message : Message)
    (b : Base) {L : ℕ} (hL : L ≤ 2 ^ 160) : (window (digestAddr parameter root message) b L).Nodup :=
  window_nodup (fun _ _ h ↦ (digestAddr_injective h).2.2.2) b hL

end leanSphincs.QuantumGame.Stopped
