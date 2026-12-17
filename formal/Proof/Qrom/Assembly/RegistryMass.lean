module

public import Proof.Qrom.Assembly.Registry
public import Proof.Qrom.Assembly.TrialDec

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) (j : @Journal p.params)
  (r : @Page p.params) {A : QReg}

theorem event_local (d : Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Trial.Local {z | visited p P w j z} (event p P w H j d) := by
  let _ := p.params
  intro x y hx hw _ hh
  refine event_change p P w H j (j' := j) (fun _ ↦ id) (fun _ ↦ id) ?_ hx
  intro z _ hn _
  rw [unionH_apply, unionH_apply, hw, hh z hn]

theorem event_push_subset (d : Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    event p P w H (j.push r) d ⊆ event p P w H j d := by
  let _ := p.params
  exact fun _ h ↦ event_push p P w H j r (fun _ _ _ _ ↦ rfl) h

theorem scanned_zero (j' : @Journal p.params) (hr : letI := p.params; r ∈ j'.pages)
    (ρ : SubState (A × (@Trial.Rt p.params).D)) (d : Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Cut.mass (event p P w H j' d) (Trial.scanned p P w r.msg r.word
      (Cut.retain {a | a.2 ∈ event p P w H j' d}ᶜ ρ) r.scan) = 0 := by
  let _ := p.params
  have hs := Trial.supp_scanned_retain p P w r.msg r.word ρ r.scan (event p P w H j' d)ᶜ
    (event_local p P w H j' d).compl (fun q hq ↦ ⟨r,hr,q,hq,rfl⟩)
  exact Cut.mass_off _ _ fun a ha ↦ (hs a a ha).1

variable (ρ : SubState (A × (@Trial.Rt p.params).D))
  (d : Multiset (@ForsPrice.View p.params)) (n : ℕ)

/-- The factor `prob` multiplies the full input potential. The projection
on the incoming register can therefore use the *next* disclosure profile. -/
theorem scanned_fresh (hf : letI := p.params; Trial.readyScan p P w r.msg r.word ρ) :
    letI := p.params
    Cut.predicted (event p P w H (j.push r)) d n (Trial.scanned p P w r.msg r.word ρ r.scan) ≤
      Trial.prob p r.word r.scan * Cut.predicted (event p P w H j) d n ρ := by
  let _ := p.params
  refine le_trans (Trial.scan_bank p P w r.msg r.word ρ hf r.scan (event p P w H (j.push r))
    _ d n (scanned_zero p P w H r _ (List.mem_cons_self ..) ρ)) ?_
  exact mul_le_mul_right (avg_mono fun _ ↦ Cut.mass_subset _ ρ (event_push_subset p P w H j r _)) _

theorem scanned_repeat (hr : letI := p.params; r ∈ j.pages) :
    letI := p.params
    Cut.predicted (event p P w H j) d n (Trial.scanned p P w r.msg r.word ρ r.scan) ≤
      Cut.predicted (event p P w H j) d n ρ := by
  let _ := p.params
  refine avg_mono fun v ↦ ?_
  let B := event p P w H j (d + (List.ofFn v : Multiset ForsPrice.View))
  have hp := Trial.indicator_payoff (A := A) p B
  have h := Trial.scan_payoff p P w r.msg r.word r.scan hp.weight
  refine le_trans (h.from_bad {a | a.2 ∈ B} ρ (c := 1) (scanned_zero p P w H r j hr ρ _) ?_) ?_
  · rw [one_mul]
    refine (hp.le _).trans ?_
    refine le_trans (le_tsum (f := fun a ↦ Cut.wt (Trial.scanned p P w r.msg r.word
      (Cut.retain {a | a.2 ∈ B} ρ) a)) r.scan) ?_
    refine (Cut.sumPost (Trial.requestScan p P w r.msg r.word) _).trans ?_
    have hh := Cut.sumPost (Trial.requestFetch p P w (A := A)) (Cut.retain {a | a.2 ∈ B} ρ)
    rwa [tsum_fintype, Fintype.sum_unique] at hh
  · rw [one_mul]
    exact (Cut.mass_diag B ρ).symm.le

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
