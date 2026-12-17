module

public import Proof.Qrpm.Multi.GraphRuntime
public import Proof.Qrpm.Multi.Patch
public import Proof.Qrpm.Multi.Coordinates
public import Proof.Qrpm.Multi.StaticCost
public import Proof.Qrpm.Multi.Private

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly QuantumBridge Spec
  Private StaticWave StaticWave.Wots Stopped Security QuantumGame.Qrpm Paths Core Ranked
open GraphRuntime.Staged.Joint (frozen_h_witness frozen_k_witness frozen_k'_witness
  inl_mem_ports inr_mem_ports)
open scoped ENNReal Classical

variable {n P : ℕ}

section rows

variable [Params] (M : Fin n → Mat) (π : Equiv.Perm (X × Z)) (y : Fin n → Round → X)
  {f : JointKey} (hi : Function.Injective (capJ M π y f))

include hi in
theorem capJ_local (i : Fin n) : Function.Injective (capAt (M i) π (y i) f) :=
  fun r r' he ↦ congrArg Prod.snd (hi (a₁ := (i,r)) (a₂ := (i,r')) he)

private theorem storedJ {x : X ⊕ X} (hx : x ∈ portsJ M π y f) :
    stored (rowsJ M π y f) x = some (f x) :=
  Couple.lookup_of_fits (expose_graph _ f) (Couple.mem_scanCells.mpr ⟨(x, f x),
    List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)

include hi in
/-- Each local program port is a program port of the common hardware. Unlike the two
key tables, the output-mask table needs the global capacity-injectivity flag. -/
theorem progOf_frozenJ (i : Fin n) (c : HwProg X Z)
    (hc : ProgOf (frozen (M i) π (y i) f) c) : ProgOf (frozenJ M π y f) c := by
  cases c with
  | programH z v =>
    obtain ⟨r, hr, rfl⟩ := frozen_h_witness (M i) π (y i) f hc
    change installed (capJ M π y f) (fun u ↦ y u.1 u.2 - (midJ M π y f u).1) z = _
    have h : ∃ u, capJ M π y f u = z := ⟨(i,r),hr⟩
    rw [installed, dite_eq_left h, show h.choose = (i,r) from hi (h.choose_spec.trans hr.symm)]
    rfl
  | programK x v =>
    obtain ⟨r, hr, rfl⟩ := frozen_k_witness (M i) π (y i) f hc
    exact storedJ M π y (mem_portsJ M π y f i ((inl_mem_ports (M i) π (y i) f x).mpr ⟨r,hr⟩))
  | programK' x v =>
    obtain ⟨r, hr, rfl⟩ := frozen_k'_witness (M i) π (y i) f hc
    exact storedJ M π y (mem_portsJ M π y f i ((inr_mem_ports (M i) π (y i) f x).mpr ⟨r,hr⟩))

end rows

variable (p : Profile) (A : Fin n → Word) (T : Fin n → Table) (b : Adversary n P Parallel.Rpm)

noncomputable def monitoredAt (π : Equiv.Perm (X × Z)) (R : Fin n → Bases)
    (w : @World p.params n) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output n × Bool) := ⊤
  let M := mats p A (table w)
  flag (Function.Injective (capJ M π (ys w) (fs w))) *
    (spongeHardwiredReadRuntime X Z (frozenJ M π (ys w) (fs w)) ()).evalDist₂ .instruments
      (graphRead p π A (table w) (ys w) b R) (SubState.basis ()) (graphWon n)

/-- Never condition the hidden comparison on a good public-key vector. -/
noncomputable def monitoredJ : ℝ≥0∞ :=
  letI := p.params
  avg fun A : Fin n → Word ↦ flag (Function.Injective A) * avg fun π ↦ avg fun R ↦
    avg (monitoredAt p A b π R)

private theorem mask_le (ha : Function.Injective A) :
    @maskBadJ p.params n (mats p A T) ≤ maskCost (n * 2^64) := by
  let _ := p.params
  refine (maskBadJ_le (mats p A T) (mats_P_inj p T ha) Load.two_le_card_state).trans
    (le_trans ?_ (maskCost_mono (card_rows_le p n)))
  rw [maskCost, mul_add]
  have he : (Fintype.card X : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)^1088)⁻¹ := by
    rw [Load.card_rate, Nat.cast_pow, Nat.cast_ofNat]
  exact add_le_add (mul_le_mul' le_rfl he.le) (mul_le_mul' le_rfl rateX_le)

private theorem patched_graph_eq :
    letI := p.params
    (avg fun T : Fin n → Table ↦ frozenWorld p
        (fun a t ↦ cappedValue p a t (fun σ ↦ Parallel.oracle P (rpmAction σ)) b) A T) =
      avg fun π ↦ avg fun R ↦ avg (monitoredAt p A b π R) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  unfold frozenWorld
  rw [avg_comm]
  refine avg_congr fun π ↦ ?_
  have hw := avg_world (fun T y f ↦ avg fun R ↦ monitoredAt p A b π R (assign T y f))
  simp only [assign_world] at hw
  rw [avg_comm (fun R ↦ monitoredAt p A b π R), ← hw]
  refine avg_congr fun T ↦ avg_congr fun y ↦ avg_congr fun f ↦ ?_
  simp only [monitoredAt, table_assign, ys_assign, fs_assign, avg_mul]
  by_cases hi : Function.Injective (capJ (mats p A T) π y f)
  · rw [flag_true hi, one_mul, one_mul]
    exact avg_cappedValue_eq_graphRun p π _ A T y (capJ_local _ _ _ hi) (progOf_frozenJ _ _ _ hi) b
  · rw [flag_false hi, zero_mul, zero_mul]

private theorem private_at_le (ha : Function.Injective A) :
    (avg fun R ↦ avg fun σ ↦ winOf (Parallel.oracle P (rpmAction σ)) (detachedN p A T R σ) b) ≤
      frozenWorld p (fun a t ↦ cappedValue p a t (fun σ ↦ Parallel.oracle P (rpmAction σ))
        (forgetₙ p b)) A T + staticCost p n (n * 2^64) := by
  let _ := p.params
  rw [avg_comm]
  refine (detached_le_capped p A T (fun σ ↦ Parallel.oracle P (rpmAction σ)) b).trans ?_
  refine (add_le_add (avg_perm_le_frozenJ (mats p A T) _
    (cappedValue_le p A T (fun σ ↦ Parallel.oracle P (rpmAction σ)) (forgetₙ p b))) le_rfl).trans ?_
  rw [add_assoc, add_comm (maskBadJ _)]
  exact add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl (le_self_add.trans le_self_add))
    (mask_le p A T ha))

theorem privateWin_le_monitored :
    privateWin p b ≤ monitoredJ p (forgetₙ p b) + staticCost p n (n * 2^64) := by
  let _ := p.params
  unfold privateWin monitoredJ
  rw [← avg_const (T := Fin n → Word) (staticCost p n _), ← avg_add]
  refine avg_mono fun a ↦ ?_
  by_cases ha : Function.Injective a
  · rw [flag_true ha, one_mul, one_mul, ← patched_graph_eq p a (forgetₙ p b),
      ← avg_const (T := Fin n → Table) (staticCost p n _), ← avg_add]
    exact avg_mono fun t ↦ private_at_le p a t b ha
  · rw [flag_false ha, zero_mul]
    exact zero_le

end leanSphincs.QuantumGame.Multi.Qrpm
