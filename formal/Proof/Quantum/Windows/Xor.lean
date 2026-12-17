module

public import Proof.Quantum.Games.Encoding
public import Proof.Generic.DigestBytes
public import Proof.Quantum.Windows.Function

@[expose] public section

/-! The static window experiment on the XOR digest table. SHAKE is arbitrary: neither a
window nor the union of the bad windows depends on its answers. -/

open Quantum.Qrom OracleComp Finset
open scoped ENNReal

namespace leanSphincs.Quantum.Windows

open Spec QuantumBridge

/-- XOR register to the scheme's little-endian bytes. -/
def digestRead : DigestResponse ≃ Vector UInt8 32 :=
  (bitsEquiv 256).symm.trans Transfer.digestBytesEquivBitVec.symm

abbrev DigestTable := Address → DigestResponse

def funHashes {A B : Type} (enc : Bytes → A) (dec : B → Bytes)
    (shake : Bytes → ℕ → Bytes) (H : A → B) : Hashes Id where
  keccak256 x := dec (H (enc x))
  shake256 := shake

private theorem reads_fun {A B : Type} (enc : Bytes → A) (dec : B → Bytes)
    (shake : Bytes → ℕ → Bytes) :
    Reads (funHashes enc dec shake) (fun H x ↦ H x) enc dec :=
  fun _ _ _ ↦ rfl

def windowHashes (shake : Bytes → ℕ → Bytes) : DigestTable → Hashes Id :=
  funHashes address (fun y ↦ (digestRead y).toList) shake

def miss : Finset DigestResponse := univ.filter fun y ↦ ¬Lands 10 (digestRead y).toList

theorem card_miss : #miss = 1023 * 2 ^ 246 := by
  refine Eq.trans ?_ card_miss_digest
  rw [Fintype.card_subtype]
  exact card_equiv digestRead fun y ↦ by simp [miss]

theorem miss_fraction : (#miss : ℝ≥0∞) / Fintype.card DigestResponse = 1023 / 1024 := by
  rw [card_miss, card_bits, ENNReal.div_eq_div_iff (by positivity) (by simp) (by norm_num)
    (by norm_num)]
  norm_num

theorem prob_miss_xor [SampleableType DigestTable] (xs : List Address) (hxs : xs.Nodup) :
    Pr{let H ← $ᵗ DigestTable}[∀ x ∈ xs, H x ∈ miss] = (1023 / 1024 : ℝ≥0∞) ^ xs.length := by
  rw [Sampling.prob_forall_mem_list_fun xs hxs miss, miss_fraction]

theorem address_inj_120 : EncInj address :=
  fun _ _ hx hy ↦ address_inj (by omega) (by omega)

theorem covers_miss : Covers (fun y ↦ (digestRead y).toList) miss := by
  intro y hy
  simpa [miss] using hy

theorem reads_xor (shake : Bytes → ℕ → Bytes) :
    Reads (windowHashes shake) (fun H x ↦ H x) address (fun y ↦ (digestRead y).toList) :=
  reads_fun address (fun y ↦ (digestRead y).toList) shake

variable [SampleableType DigestTable]

/-- Every start and message for a fixed public pair. -/
theorem prob_miss_xor_fixed (shake : Bytes → ℕ → Bytes) {P root : Bytes}
    (hP : P.length = N) (hr : root.length = N) :
    Pr{let H ← $ᵗ DigestTable}[¬WindowHit (windowHashes shake H) P root 10 (2 ^ 20)] <
      ((2 : ℝ≥0∞) ^ 960)⁻¹ :=
  qrom_window_cutoff (reads_xor shake) address_inj_120 covers_miss miss_fraction hP hr

/-- The root may be an arbitrary function of the table, including the key-generation root. -/
theorem prob_miss_xor_rootOf (shake : Bytes → ℕ → Bytes) {P : Bytes} (hP : P.length = N)
    (rootOf : DigestTable → Bytes) (hr : ∀ H, (rootOf H).length = N) :
    Pr{let H ← $ᵗ DigestTable}[¬WindowHit (windowHashes shake H) P (rootOf H) 10 (2 ^ 20)] <
      ((2 : ℝ≥0∞) ^ 800)⁻¹ :=
  qrom_window_cutoff_rootOf (reads_xor shake) address_inj_120 covers_miss miss_fraction hP rootOf hr

end leanSphincs.Quantum.Windows

end
