module

public import Proof.Quantum.Stopped.Events
public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Sponge.Reads.Single
public import Proof.Quantum.Sponge.Assembly.Collision

@[expose] public section

/-! # End reads: upward-closed database events and the 920-call verifier

The final classical verification is a deterministic read algorithm. Its acceptance and C1's event
are turned into database events in two ways.

* **QROM, recorded reads.** `HeldUp P` is the set of databases holding some log with property `P`.
  It is upward closed (`heldUp_mono`, `heldUp_fill`). Any event of the leaf, the result and the read
  log implying `P` of the log has probability at most the joint weight of `HeldUp P` plus the
  explicit end-read error `2 l / |Y|` for `l` reads (`qrom_endRead_heldUp`, from
  `qromEvalDistMap_withReads_le`).
* **QRPM, the verifier's basis footprint.** Over partial tables of basis answers, `VerdictHeld pk f b`
  holds the answers of a footprint of at most `920` permutation calls on which the verdict `b` of the
  forgery `f` depends (`Games.Verifier.verifier_footprint`). It is upward closed
  (`verdictHeld_mono`, `verdictHeld_fill`), contains every table holding a reference permutation's
  answers on its footprint (`exists_footprint_mem_verdictHeld`), and fixes the verdict of every
  permutation completing the table (`verify_eq_of_mem_verdictHeld`). Hence acceptance with a consistent
  log puts C1's event at every completion (`event_of_mem_verdictHeld`). No distribution of the forgery
  is assumed.
* **Changing the permutation under the verifier.** Over a family of permutations differing from the
  reference at each basis query with averaged probability `δ`, the averaged event is at most the
  reference win plus `920 δ` (`avg_event_le_verifier`).
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace leanSphincs.QuantumGame.Stopped

/-! ### Upward-closed events of a recorded log -/

section heldUp

variable {X Y : Type}

/-- The databases holding some log with property `P`. -/
def HeldUp (P : List (X × Y) → Prop) : Set (X → Option Y) :=
  {D | ∃ log, P log ∧ ∀ e ∈ log, D e.1 = some e.2}

/-- A database holding every entry of `D` holds every log `D` holds. -/
theorem heldUp_mono {P : List (X × Y) → Prop} {D D' : X → Option Y}
    (hD : ∀ x y, D x = some y → D' x = some y) (h : D ∈ HeldUp P) : D' ∈ HeldUp P := by
  obtain ⟨log, hP, hlog⟩ := h
  exact ⟨log, hP, fun e he ↦ hD _ _ (hlog e he)⟩

/-- **Upward closure**: filling an empty cell keeps the event. -/
theorem heldUp_fill [DecidableEq X] {P : List (X × Y) → Prop} {D : X → Option Y}
    (h : D ∈ HeldUp P) {x : X} (hx : D x = none) (y : Y) :
    Function.update D x (some y) ∈ HeldUp P := by
  refine heldUp_mono (fun x' y' hx' ↦ ?_) h
  have hne : x' ≠ x := by
    rintro rfl
    rw [hx] at hx'
    contradiction
  rw [Function.update_of_ne hne, hx']

/-- The empty database is outside the event unless the empty log has the property. -/
theorem not_mem_heldUp_empty {P : List (X × Y) → Prop} (h : ¬P []) :
    (fun _ ↦ none : X → Option Y) ∉ HeldUp P := by
  rintro ⟨log, hP, hlog⟩
  cases log with
  | nil => exact h hP
  | cons e _ => exact absurd (hlog e List.mem_cons_self) (by simp)

/-- The log of classical reads as pairs. -/
def logPairs (log : QueryLog (X →ₒ Y)) : List (X × Y) :=
  log.map fun e ↦ (e.1, e.2)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [AddCommGroup Y]

open _root_.Quantum _root_.Quantum.Sponge in
open scoped Classical in
/-- **The end-read bound for an upward-closed event.** After a quantum program, classical reads
making at most `l` queries: any event of the leaf, the result and the read log whose log has
property `P` has probability at most the joint weight of the databases in `HeldUp P`, plus the
end-read error `2 l / |Y|`. -/
theorem qrom_endRead_heldUp {W : QReg → Type} {A : QReg} {β : Type}
    (x : QuantumComp LocalSig.instruments.{0} (qromSpec X Y) W A)
    (oa : (Σ u, W u) → OracleComp (X →ₒ Y) β) {l : ℕ} (hl : ∀ p, IsTotalQueryBound (oa p) l)
    (ρ : SubState A) (E : (Σ u, W u × β × QueryLog (X →ₒ Y)) → Prop) [DecidablePred E]
    (P : List (X × Y) → Prop) (hP : ∀ q, E q → P (logPairs q.2.2.2)) :
    qromEvalDistMap .instruments (withReads x (qromReadImpl X Y) oa) ρ
        (fun _ q ↦ decide (E q)) {true} ≤
      jointLaw (compressedRuntime X Y) .instruments (withReads x (qromReadImpl X Y) oa) ρ
          (fun _ D ↦ decide (D ∈ HeldUp P)) {true} +
        ENNReal.ofReal (2 * l / Fintype.card Y) := by
  refine (qromEvalDistMap_withReads_le x oa hl ρ E).trans (add_le_add_left ?_ _)
  refine jointLaw_true_mono _ _ _ _ fun q D h ↦ ?_
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨logPairs q.2.2.2, hP q h.1, fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact h.2 e' he'⟩

end heldUp

/-! ### The verifier's footprint as a database event -/

section verifier

open Spec Model

/-- A partial table of permutation basis answers. -/
abbrev BasisDb := BasisQuery → Option KeccakState

/-- The permutation is consistent with every recorded answer of the table. -/
def Completes (D : BasisDb) (τ : Equiv.Perm KeccakState) : Prop :=
  ∀ t y, D t = some y → basisAnswer τ t = y

/-- The verdict of the verifier on a forgery under a permutation. -/
def verdict (τ : Equiv.Perm KeccakState) (pk : PK) (f : F) : Bool :=
  (Gen.verify (hashesOf τ) pk f.1.toList f.2).run

/-- The tables holding a footprint of at most `920` basis answers of some permutation, on which
the verdict `b` depends. -/
def VerdictHeld (pk : PK) (f : F) (b : Bool) : Set BasisDb :=
  {D | ∃ π : Equiv.Perm KeccakState, ∃ L : List BasisQuery, L.length ≤ 920 ∧ verdict π pk f = b ∧
    (∀ τ : Equiv.Perm KeccakState, (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) →
      verdict τ pk f = verdict π pk f) ∧
    ∀ t ∈ L, D t = some (basisAnswer π t)}

theorem verdictHeld_mono {pk : PK} {f : F} {b : Bool} {D D' : BasisDb}
    (hD : ∀ t y, D t = some y → D' t = some y) (h : D ∈ VerdictHeld pk f b) :
    D' ∈ VerdictHeld pk f b := by
  obtain ⟨π, L, hL, hb, hdep, hD₀⟩ := h
  exact ⟨π, L, hL, hb, hdep, fun t ht ↦ hD _ _ (hD₀ t ht)⟩

/-- **Upward closure**: filling an empty cell keeps the event. -/
theorem verdictHeld_fill {pk : PK} {f : F} {b : Bool} {D : BasisDb} (h : D ∈ VerdictHeld pk f b)
    {t : BasisQuery} (ht : D t = none) (y : KeccakState) :
    Function.update D t (some y) ∈ VerdictHeld pk f b := by
  refine verdictHeld_mono (fun t' y' ht' ↦ ?_) h
  have hne : t' ≠ t := by
    rintro rfl
    rw [ht] at ht'
    contradiction
  rw [Function.update_of_ne hne, ht']

/-- **Every table holding a permutation's answers on its verifier footprint** (at most `920`
basis calls) is in the event of its verdict. -/
theorem exists_footprint_mem_verdictHeld (π : Equiv.Perm KeccakState) (pk : PK) (f : F) :
    ∃ L : List BasisQuery, L.length ≤ 920 ∧
      ∀ D : BasisDb, (∀ t ∈ L, D t = some (basisAnswer π t)) →
        D ∈ VerdictHeld pk f (verdict π pk f) := by
  obtain ⟨L, hL, hdep⟩ := verifier_footprint π pk f
  exact ⟨L, hL, fun D hD ↦ ⟨π, L, hL, rfl, fun τ hτ ↦ (hdep τ hτ).symm, hD⟩⟩

/-- A table holding a permutation's whole graph is in the event of its verdict. -/
theorem graph_mem_verdictHeld (π : Equiv.Perm KeccakState) (pk : PK) (f : F) :
    (fun t ↦ some (basisAnswer π t) : BasisDb) ∈ VerdictHeld pk f (verdict π pk f) := by
  obtain ⟨L, -, h⟩ := exists_footprint_mem_verdictHeld π pk f
  exact h _ fun _ _ ↦ rfl

/-- **The event fixes the verdict of every completion.** -/
theorem verify_eq_of_mem_verdictHeld {pk : PK} {f : F} {b : Bool} {D : BasisDb}
    (h : D ∈ VerdictHeld pk f b) {τ : Equiv.Perm KeccakState} (hτ : Completes D τ) :
    verdict τ pk f = b := by
  obtain ⟨π, L, -, hb, hdep, hD⟩ := h
  rw [hdep τ fun t ht ↦ (hτ t _ (hD t ht)).symm, hb]

/-- Tables of the two verdicts have no common completion. -/
theorem not_completes_of_mem_verdictHeld {pk : PK} {f : F} {D : BasisDb}
    (ht : D ∈ VerdictHeld pk f true) (hf : D ∈ VerdictHeld pk f false) (τ : Equiv.Perm KeccakState) :
    ¬Completes D τ := fun hτ ↦ by
  have h₁ := verify_eq_of_mem_verdictHeld ht hτ
  rw [verify_eq_of_mem_verdictHeld hf hτ] at h₁
  contradiction

open leanSphincs.Security.QuantumClassification in
/-- **C1 from the accepting database event.** At any permutation completing a table of the
accepting event, under the key of a seed and with a log consistent with that permutation's signer,
a forgery that is not a logged replay has C1's event. -/
theorem event_of_mem_verdictHeld (p : Profile) (τ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (f : F) {D : BasisDb}
    (hD : D ∈ VerdictHeld (Id.run (Gen.keygen (hashesOf τ) s.toList p.b)).1 f true)
    (hτ : Completes D τ) (log : SignLog Req Bytes) (hlog : Consistent (byteSign p τ s) log)
    (hfresh : ¬LogReplay log f.1 f.2) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf τ⟩
    Event (keccakOf τ) (fixedKeys (keccakOf τ) (shakeOf τ) (decSeed s)).1 (decSeed s)
      (log.map fun entry ↦ (decMessage entry.1,
        fixedSign (keccakOf τ) (shakeOf τ) (fixedKeys (keccakOf τ) (shakeOf τ) (decSeed s)).2
          (decMessage entry.1)))
      (decMessage f.1) (decSignature p f.2) :=
  event_bytes_of_consistent p τ s log hlog f.1 f.2 (verify_eq_of_mem_verdictHeld hD hτ) hfresh

open _root_.Quantum in
/-- **The verifier under a changed permutation.** If the reference game verifies with `π` and the
compared games with `τ θ` under the same public key, and each basis query's answer changes with
averaged probability at most `δ`, the averaged compared event is at most the reference win plus
`920 δ`. The forgery may depend arbitrarily on the reference interaction. -/
theorem avg_event_le_verifier {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg}
    (A : Action R) (h : Honest) (g : Θ → Honest) (a : Adversary R) (π : Equiv.Perm KeccakState)
    (τ : Θ → Equiv.Perm KeccakState) (pk : PK) (hh : ∀ f, h.verify f = verdict π pk f)
    (hg : ∀ θ f, (g θ).verify f = verdict (τ θ) pk f) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    avg (fun θ ↦ Compare.event A h a (g θ)) ≤ win A h a + 920 * δ :=
  Compare.avg_event A h g a fun f ↦ by
    simp only [hh, hg]
    exact avg_changed_verifier π τ hc pk f

end verifier

end leanSphincs.QuantumGame.Stopped
