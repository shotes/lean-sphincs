module

public import Proof.Qrom.Assembly.RegistryMass
public import Proof.Qrom.Assembly.PageData
public import Proof.Qrom.Assembly.Deploy
public import Proof.Quantum.Read.NoBot

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)
  (j : @Journal p.params) (l : Log) (t : Cut.Memo) {A : QReg}

/-- Hardware is present exactly for issued batches, including the initial public fetch. -/
structure Hardware (W : Hw DigestResponse Address) : Prop where
  fits : Deploy.Fits (Deploy.table p P w) W
  on : ∀ g ∈ @Journal.batches p.params j, Deploy.Holds p P w g W
  off : ∀ z, ¬ installed p P w j z → W.1 z = none

/-- `H` is used only on the fixed trial sector. The rest of the quantum
register can be entangled with the entire adversary workspace. -/
structure Stable (ρ : SubState (A × (@Trial.Rt p.params).D)) : Prop where
  hw : letI := p.params; Trial.Supp {s | Hardware p P w j s.2.1} ρ.matrix
  total : letI := p.params; Trial.DSupp {s | NoBotDb s.1} ρ.matrix
  fixed : letI := p.params; Trial.DSupp (Sector.secSet _ (trialSet p P w) H) ρ.matrix
  reads : letI := p.params; ∀ r ∈ j.pages, Trial.DSupp
    (Trial.Rep (parameter p P w) (data p P w) (decMessage r.msg) r.scan) ρ.matrix

noncomputable def account : Cut.Account (@Trial.Rt p.params).D (@Journal p.params) :=
  letI := p.params
  { valid := fun j l t _ _ ρ ↦
      Journal.Fits (pageValid p P w H) (pageReply p P w) j l t ∧ Stable p P w H j ρ
    bank := fun j s ρ ↦ Cut.predicted (event p P w H j) j.seen s ρ
    rate := fun j s ↦ Cut.forecast (fun d ↦ 6 * rateH d) j.seen s
    verify := 2^12
    fixed := (2^44)⁻¹
    step := (2^57)⁻¹ }

theorem hardware_start : letI := p.params; Hardware p P w Journal.start (Deploy.initW p P w) := by
  let _ := p.params
  classical
  constructor
  · intro z y hy
    change (if z ∈ Deploy.cells p P w none then Deploy.table p P w z else none) = some y at hy
    split at hy
    · exact hy
    · contradiction
  · intro g hg u hu
    obtain rfl := List.mem_singleton.mp (show g ∈ [none] from hg)
    change (if _ then _ else _) = _
    rw [ite_eq_left (Deploy.mem_cells p P w hu), Deploy.table_cell]
  · intro z hz
    change (if _ then _ else _) = _
    refine ite_eq_right fun h ↦ hz ?_
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨none,List.mem_singleton_self _,u,mem_batchRows.mp hu,rfl⟩

theorem hardware_stamp {s s' : @Store p.params} {j' : @Journal p.params} (r : @Page p.params)
    (hh : Hardware p P w j s.2.1)
    (h : letI := p.params; ∀ b, b ∈ j'.batches ↔ b = r.batch ∨ b ∈ j.batches)
    (he : letI := p.params; Deploy.dw s' = Deploy.stamp (Deploy.cells p P w r.batch)
      (Deploy.table p P w) (Deploy.dw s)) : Hardware p P w j' s'.2.1 := by
  let _ := p.params
  rw [show s'.2.1 = _ from congrArg Prod.snd he]
  constructor
  · exact Deploy.stamp_fits _ _ _ hh.fits
  · intro g hg u hu
    rcases (h g).mp hg with rfl | hb
    · exact Deploy.stamp_holds _ _ _ _ _ u hu
    · exact Deploy.stamp_mono _ _ _ hh.fits (hh.on g hb u hu)
  · intro z hz
    have hn : z ∉ Deploy.cells p P w r.batch := by
      intro hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact hz ⟨r.batch,(h _).mpr (.inl rfl),u,mem_batchRows.mp hu,rfl⟩
    rw [Deploy.stamp_hw_of_notMem _ _ _ hn]
    refine hh.off z fun hw ↦ hz ?_
    obtain ⟨g,hg,s,hs,he⟩ := hw
    exact ⟨g,(h _).mpr (.inr hg),s,hs,he⟩

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
