module

public import Proof.Quantum.StaticWave.GraphRequest
public import Proof.Qrom.Assembly.SelectionCost
public import Proof.Qrom.Assembly.WinHit
public import Proof.Qrom.Assembly.RecordGame

@[expose] public section

open OracleComp OracleSpec IPFunctor

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Private Stopped QuantumBridge Security Security.Graph Security.PrunedGraph SignatureWitness
  TargetAssignment Concrete Completeness Graph GraphView StaticWave.GraphSigner Qrpm.Core
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge

namespace Selector

variable [Params] (P : PublicParameter)

open scoped Classical in
/-- The key can be identified from the address alone, without inspecting its reply. -/
noncomputable def update (x : Input) (s : SelMem) (y : Option DigestResponse) : SelMem :=
  if h : ∃ K, EncCell P K (address x.val) then selPick h.choose (address x.val) s y else s

theorem update_trial (data : PublicData) (i : Index) (l : Layer) (c : ℕ) :
    update P (trialInput P data i l c) = selPick (keyAt i l)
      (trialCell P (keyAt i l) (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l))
        (BitVec.ofNat counterBits c)) := by
  let x := trialInput P data i l c
  have he : EncCell P (keyAt i l) (address x.val) :=
    ⟨_, BitVec.ofNat counterBits c, (Qrom.Graph.keyMessage_length data l (treeIndexAt i l)
      (leafIndexAt i l)).trans hashBytes_eq.symm, rfl⟩
  have hx : ∃ K, EncCell P K (address x.val) := ⟨_, he⟩
  funext s y
  unfold update
  rw [dite_eq_left hx, encCell_unique hx.choose_spec he]
  rfl

theorem update_digest (data : PublicData) (m : Message) (b : Base) (s : SelMem)
    (y : Option DigestResponse) : update P (digestInput P data m b) s y = s := by
  unfold update
  split
  · rename_i h
    obtain ⟨K, msg, c, hm, h⟩ := h
    have henc := length_encInput P K c hm
    have hd : (digestInput P data m b).val.length = 120 := by
      change (messageDigestInput P data.root m (toRand b)).length = _
      rw [messageDigestInput_length', hashBytes_eq]
    have hlen := congrArg List.length (address_inj (by omega) (by omega) h)
    omega
  · rfl

variable (H : Digests) {α β : Type}

def value (x : Input) := out (H (address x.val))

noncomputable def follow : Calls α → SelMem → SelMem
  | .pure _, s => s
  | .call x k, s => follow (k (value H x)) (update P x s (some (H (address x.val))))

theorem follow_bind (x : Calls α) (k : α → Calls β) (s : SelMem) :
    follow P H (x >>= k) s = follow P H (k (x.eval (value H))) (follow P H x s) := by
  induction x generalizing s with
  | pure => rfl
  | call q g ih => exact ih (value H q) _

theorem follow_map (x : Calls α) (k : α → β) (s : SelMem) :
    follow P H (k <$> x) s = follow P H x s :=
  follow_bind P H x (fun a ↦ .pure (k a)) s

/-- The digest phase does not mutate the WOTS memory, even on exhaustion. -/
theorem follow_search (data : PublicData) (m : Message) (bs : List Base) (s : SelMem) :
    follow P H (search P data m bs) s = s := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [search, follow, update_digest]
    split
    · rfl
    · rw [follow_map, ih]

/-- Early stop on the first codeword agrees with all `n` updates: `selPick` is a no-op
on an already selected key. In particular a repeated request does not change the record. -/
theorem follow_word (data : PublicData) (i : Index) (l : Layer) (n c : ℕ) (s : SelMem) :
    follow P H (tryWord P data i l n c) s =
      selTrials P H (keyAt i l) (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) n c s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [tryWord, follow, update_trial, selTrials]
    split
    · rename_i code hc
      rw [follow]
      refine (selTrials_of_ne_none P H _ ?_ _ _).symm
      rw [selPick_some]
      change ((TargetSum.decodeOutput (value H (trialInput P data i l c))).elim s _) _ ≠ none
      rw [hc, Option.elim_some]
      split
      · rw [Function.update_self]; exact Option.some_ne_none _
      · assumption
    · exact ih _ _

section read

variable (B : QReg)

noncomputable def port (x : Input) : QComp (Rd SelMem) B B HashOutput :=
  (readCall (.readH (address x.val) (update P x)) B).map fun r ↦ out (r.1.getD 0)

theorem reads (t : SpongeKeys DigestResponse Address) (W₀ W : Hw DigestResponse Address)
    (s₀ : SelMem) (x : Calls α) (s : SelMem) :
    ReadsFrom t W₀ s₀ W s (follow P (overwrite W t).1 x s)
      (compile (port P B) x) (x.eval (value (overwrite W t).1)) := by
  induction x generalizing s with
  | pure a => exact readsFrom_pure s a
  | call q k ih =>
    have hc := readsFrom_readCall (t := t) (W₀ := W₀) (W := W) (m₀ := s₀) s
      (.readH (address q.val) (update P q)) B
    exact (hc.map (fun r ↦ out (r.1.getD 0))).bind (ih _ _)

theorem port_cost (κ : (Rd SelMem).Port → ℕ) (x : Input) :
    IPFunctor.IFreeM.IsChargeBound (port P B x) (portCharge κ)
      (κ (.inr (.readH (address x.val) (update P x)))) := by
  unfold port
  rw [QuantumComp₂.map_eq_bind_pure]
  exact IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (isChargeBound_readCall κ _ _)
    fun _ ↦ IFreeM.isChargeBound_pure _ _) (Nat.add_zero _).le

end read

variable [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed) (data : PublicData)
  (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
  (hd : DataCorrect f P seed data) (hg : leanSphincs.Quantum.Selection.WotsGood f P seed)
include hf hd hg

theorem word_effect {i : Index} (hi : Landed i) (l : Layer) (s : SelMem) (K : OtsKey) :
    follow P H (tryWord P data i l (2^19) 0) s K =
      if K = keyAt i l ∧ s K = none then honestSel P f K (keyMessageValue f P seed K) else s K := by
  rw [follow_word]
  by_cases h : K = keyAt i l
  · subst K
    by_cases hs : s (keyAt i l) = none
    · have hm : data.keyMessage l (treeIndexAt i l) (leafIndexAt i l) = canonicalMessage f P seed i l :=
        hd.keyMessage l _ _ ⟨i, hi, rfl, rfl⟩
      have hlen := (Qrom.Graph.keyMessage_length data l (treeIndexAt i l) (leafIndexAt i l)).trans
        hashBytes_eq.symm
      rw [ite_eq_left ⟨rfl, hs⟩, selTrials_self P f H hf _ hlen _ _ hs, hm]
      exact congrArg (Option.map _) (hg.firstEncoding_eq hi l).symm
    · rw [ite_eq_right (fun h ↦ hs h.2), selTrials_of_ne_none _ _ _ hs]
  · rw [ite_eq_right fun h' ↦ h h'.1, selTrials_apply_ne _ _ h]

end Selector
end leanSphincs.QuantumGame.Qrom.Assembly
