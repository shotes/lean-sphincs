module

public import Proof.Qrom.Assembly.Split
public import Proof.Qrom.Assembly.CommitTarget
public import Proof.Qrom.Assembly.ScannedBank
public import Proof.Quantum.StaticWave.Journal

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Graph TargetAssignment
  leanSphincs.Quantum.Fibers leanSphincs.Quantum.Selection
open scoped ENNReal Classical

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)
  (j : @Journal p.params)

noncomputable abbrev parameter := letI := p.params; par p P (tab w)
noncomputable abbrev chains := letI := p.params; otsT (Wots.shakeTable P (tab w)) Wots.privSeed
noncomputable abbrev forest := letI := p.params; ftsT (Wots.shakeTable P (tab w)) Wots.privSeed
noncomputable abbrev boundaryLabels := letI := p.params; surT (Wots.shakeTable P (tab w)) Wots.privSeed
noncomputable abbrev rootHash := letI := p.params; (trialData p P w).root
noncomputable def selected := letI := p.params; Commit.staticSel (parameter p P w) (trialData p P w) (xorTable H)

def visited (z : Address) : Prop :=
  letI := p.params
  ∃ r ∈ j.pages, ∃ x ∈ r.scan, z = location (parameter p P w) (data p P w) r.msg x.1

def installed (z : Address) : Prop :=
  letI := p.params
  ∃ g ∈ j.batches, ∃ t : Act, issued g t.val ∧ z = cellOf P w t

def staticAt (z : Address) := z ∈ trialSet p P w

noncomputable def targets (d : Multiset (@ForsPrice.View p.params)) :=
  letI := p.params
  tgtH (parameter p P w) (chains p P w) (forest p P w) (boundaryLabels p P w)
    (rows w) (rootHash p P w) (keptLeaves d) (visited p P w j) (selected p P w H)
    (installed p P w j) (staticAt p P w)

noncomputable def event (d : Multiset (@ForsPrice.View p.params)) : Set (@Store p.params) :=
  letI := p.params
  BadH (parameter p P w) (chains p P w) (forest p P w) (boundaryLabels p P w)
    (rows w) (rootHash p P w) (keptLeaves d) (visited p P w j) (selected p P w H)
    (installed p P w j) (staticAt p P w)

theorem visited_digest {z : Address} (hz : visited p P w j z) :
    letI := p.params
    DigestCell (parameter p P w) (rootHash p P w) z := by
  let _ := p.params
  obtain ⟨r,_,x,_,rfl⟩ := hz
  refine ⟨decMessage r.msg, toRand x.1, ?_⟩
  change address (messageDigestInput _ (data p P w).root _ _) = _
  rw [root_trialData]

theorem installed_cell {z : Address} (hz : installed p P w j z) :
    letI := p.params
    ∃ t : Act, z = cellOf P w t := by
  let _ := p.params
  obtain ⟨_,_,t,_,he⟩ := hz
  exact ⟨t,he⟩

theorem targets_empty (d : Multiset (@ForsPrice.View p.params)) (z : Address)
    (hz : installed p P w j z ∨ visited p P w j z ∨ staticAt p P w z) :
    targets p P w H j d z = ∅ := by
  let _ := p.params
  rcases hz with hi | hv | ht
  · obtain ⟨t,rfl⟩ := installed_cell p P w j hi
    exact tgtH_installed _ _ _ _ _ _ _ _ _ _ _ (t := t) hi
  · exact tgtH_exempt _ _ _ _ _ _ _ _ _ _ _ (visited_digest p P w j hv) hv
  · obtain ⟨K,_,hk⟩ := Commit.encCell_of_mem_trialAddrs (parameter p P w) (trialData p P w) ht
    exact tgtH_static _ _ _ _ _ _ _ _ _ _ _ hk ht

theorem event_mono (d d' : Multiset (@ForsPrice.View p.params)) (hd : d ≤ d') :
    event p P w H j d ⊆ event p P w H j d' := by
  let _ := p.params
  exact badH_increase _ _ _ _ _ _ _ _ _ _ hd

theorem event_change {j' : @Journal p.params}
    (hv : ∀ z, visited p P w j z → visited p P w j' z)
    (hi : ∀ z, installed p P w j z → installed p P w j' z)
    {x x' : @Store p.params} {d : Multiset (@ForsPrice.View p.params)}
    (he : ∀ z, ¬installed p P w j' z → ¬visited p P w j' z → ¬staticAt p P w z →
      unionH x' z = unionH x z) (hb : x' ∈ event p P w H j' d) : x ∈ event p P w H j d := by
  let _ := p.params
  exact badH_decrease _ _ _ _ _ _ _ _ _ _ hv hi he (targets_empty p P w H j' d) hb

theorem event_push (r : @Page p.params) {x x' : @Store p.params}
    {d : Multiset (@ForsPrice.View p.params)}
    (he : letI := p.params
      ∀ z, (∀ t : Act, issued r.batch t.val → z ≠ cellOf P w t) →
        (∀ c ∈ r.scan, z ≠ location (parameter p P w) (data p P w) r.msg c.1) →
        ¬staticAt p P w z → unionH x' z = unionH x z)
    (hb : letI := p.params; x' ∈ event p P w H (j.push r) d) : x ∈ event p P w H j d := by
  let _ := p.params
  refine event_change p P w H j (j' := j.push r) ?_ ?_ ?_ hb
  · rintro z ⟨s,hs,hz⟩; exact ⟨s,List.mem_cons_of_mem _ hs,hz⟩
  · rintro z ⟨g,hg,hz⟩; exact ⟨g,List.mem_cons_of_mem _ hg,hz⟩
  · intro z hn hv
    exact he z (fun t ht e ↦ hn ⟨r.batch,List.mem_cons_self ..,t,ht,e⟩)
      (fun c hc heq ↦ hv ⟨r,List.mem_cons_self ..,c,hc,heq⟩)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
