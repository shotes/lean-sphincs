module

public import Proof.Qrpm.Assembly.TrialScanG
public import Proof.Qrpm.Assembly.RepeatPage

@[expose] public section

/-!
# Reachable leaves of the guarded scan carry their page

Along a reachable leaf of the guarded scan (`Trial.Reached`) every call measured answers
`rAns r₁ r₂ r₃` for its three reads, and the transcript is the stopped scan of the page of those
answers (`tout_eq_outq`). This file threads an arbitrary invariant `Inv h L ρ` (history `h`,
recorded calls `L`, state `ρ`) along a reachable leaf.

* `wt_g₃_le`, `Reached.wt_le`: the weight never increases along a leaf.
* `Reached.calls`: if every call either kills the branch (`wt = 0`) or carries the invariant from
  `L` to `L ++ [(inState (inp b), rAns r₁ r₂ r₃)]`, then on distinct candidates every reachable
  leaf has weight `0`, or there is a page `a` whose stopped scan is the transcript and the invariant
  holds at `L ++ scanCalls π inp hit a bs`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load Base.Domination
open scoped Kronecker ENNReal ComplexOrder

/-! ## Pages agreeing on the candidates -/

section congr

variable (π : Equiv.Perm (X × Z)) (inp : Base → GraphSigner.Input) (hit : HashOutput → Bool)

theorem grindR_congr {D Y : Type} (hit' : Y → Bool) {read read' : D → Y} :
    ∀ {ds : List D}, (∀ d ∈ ds, read d = read' d) → grindR hit' read ds = grindR hit' read' ds
  | [], _ => rfl
  | d :: ds, h => by
    simp only [grindR, h d List.mem_cons_self,
      grindR_congr hit' fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd')]

theorem scanCalls_congr {q q' : Base → Ans} :
    ∀ {bs : List Base}, (∀ b ∈ bs, q b = q' b) → scanCalls π inp hit q bs = scanCalls π inp hit q' bs
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b List.mem_cons_self
    simp only [scanCalls, yq, hb, scanCalls_congr fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')]
    rfl

end congr

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  {κ : Type} (G₁ : κ → X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
    Set (Live.State X Z S M))
  (upd : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → κ)
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

local notation "St" => Live.State X Z S M

/-- The answers measured by the three reads of a call. -/
def rAns (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M)) : Ans :=
  (r₁.1.getD 0, r₂.1.getD 0, r₃.1.getD 0)

/-- **The digest answered is the digest of the measured page.** -/
theorem tout_eq_outq (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : tout π s r₁ r₂ r₃ = outq π s (rAns r₁ r₂ r₃) :=
  rfl

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem wq_rAns (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : wq π s (rAns r₁ r₂ r₃) = wv π s r₁ :=
  rfl

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem cq_rAns (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) : cq π s (rAns r₁ r₂ r₃) = cv π s r₁ r₂ :=
  rfl

/-- **One guarded call does not increase the weight.** -/
theorem wt_g₃_le (G₁' : X × Z → Option Z × (Finset S × M) → Set St)
    (G₂' : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set St)
    (s : X × Z) (u' : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M)) :
    wt (g₃ m₀ π G₁' G₂' s u' ρ r₁ r₂ r₃) ≤ wt ρ := by
  calc wt (g₃ m₀ π G₁' G₂' s u' ρ r₁ r₂ r₃) ≤ wt (g₂ m₀ π G₁' G₂' s ρ r₁ r₂) :=
        (le_tsum _ r₃).trans (tsum_wt_g₃ m₀ π G₁' G₂' s u' ρ r₁ r₂)
    _ ≤ wt (g₁ m₀ G₁' s ρ r₁) := (le_tsum _ r₂).trans (tsum_wt_g₂ m₀ π G₁' G₂' s ρ r₁)
    _ ≤ wt ρ := (le_tsum _ r₁).trans (tsum_wt_g₁ m₀ G₁' s ρ)

/-- **The weight never increases along a reachable leaf.** -/
theorem Reached.wt_le {h : κ} {bs : List Base} {ρ : SubState (A × St)}
    {tr : List (Base × HashOutput)} {σ : SubState (A × St)}
    (hr : Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ) : wt σ ≤ wt ρ := by
  induction hr with
  | nil => exact le_rfl
  | hit r₁ r₂ r₃ _ => exact wt_g₃_le m₀ π _ _ _ _ _ r₁ r₂ r₃
  | miss r₁ r₂ r₃ _ _ ih => exact ih.trans (wt_g₃_le m₀ π _ _ _ _ _ r₁ r₂ r₃)

theorem scanCalls_length_le (q : Base → Ans) :
    ∀ bs : List Base, (scanCalls π inp hit q bs).length ≤ bs.length
  | [] => le_rfl
  | b :: bs => by
    simp only [scanCalls, List.length_cons]
    split_ifs
    · simp
    · exact Nat.succ_le_succ (scanCalls_length_le q bs)

/-- **Invariants along a reachable leaf.** If every call either kills the branch or carries the
invariant from `(L, b :: bs)` to `(L ++ [(inState (inp b), rAns r₁ r₂ r₃)], bs)` (the recorded
calls and the remaining candidates), then every reachable leaf of a scan over distinct candidates
has weight `0`, or its transcript is the stopped scan of a page `a` and the invariant holds at
`L ++ scanCalls π inp hit a bs` with some remaining candidates. -/
theorem Reached.calls (Inv : κ → List Call → List Base → SubState (A × St) → Prop)
    (step : ∀ h L b bs ρ (r₁ r₂ : Option Z × (Finset S × M)) (r₃ : Option X × (Finset S × M)),
      Inv h L (b :: bs) ρ →
      wt (g₃ m₀ π (G₁ h) (G₂ h) (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃) = 0 ∨
        Inv (upd h (inState (inp b)) r₁ r₂) (L ++ [(inState (inp b), rAns r₁ r₂ r₃)]) bs
          (g₃ m₀ π (G₁ h) (G₂ h) (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃))
    {h : κ} {bs : List Base} {ρ : SubState (A × St)} {tr : List (Base × HashOutput)}
    {σ : SubState (A × St)} (hr : Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ)
    (hnd : bs.Nodup) {L : List Call} (hinv : Inv h L bs ρ) :
    wt σ = 0 ∨ ∃ h' a bs', tr = grindR hit (yq π inp a) bs ∧
      Inv h' (L ++ scanCalls π inp hit a bs) bs' σ := by
  induction hr generalizing L with
  | nil h ρ =>
    exact .inr ⟨h, fun _ ↦ (0, 0, 0), [], rfl, by simpa [scanCalls] using hinv⟩
  | @hit h b bs ρ r₁ r₂ r₃ hy =>
    rcases step h L b bs ρ r₁ r₂ r₃ hinv with hz | hi
    · exact .inl hz
    refine .inr ⟨upd h (inState (inp b)) r₁ r₂, fun _ ↦ rAns r₁ r₂ r₃, bs, ?_, ?_⟩
    · have hy' : hit (yq π inp (fun _ ↦ rAns r₁ r₂ r₃) b) = true := hy
      have hg : grindR hit (yq π inp (fun _ ↦ rAns r₁ r₂ r₃)) (b :: bs) =
          [(b, yq π inp (fun _ ↦ rAns r₁ r₂ r₃) b)] := by
        simp only [grindR, hy', ↓reduceIte]
      rw [hg]
      rfl
    · have hy' : hit (yq π inp (fun _ ↦ rAns r₁ r₂ r₃) b) = true := hy
      have hsc : scanCalls π inp hit (fun _ ↦ rAns r₁ r₂ r₃) (b :: bs) =
          [(inState (inp b), rAns r₁ r₂ r₃)] := by
        simp only [scanCalls, hy', ↓reduceIte]
      rw [hsc]
      exact hi
  | @miss h b bs ρ tr σ r₁ r₂ r₃ hy hr ih =>
    rcases step h L b bs ρ r₁ r₂ r₃ hinv with hz | hi
    · exact .inl (le_antisymm ((Reached.wt_le m₀ π G₁ G₂ upd inp u hit hr).trans hz.le) bot_le)
    have hnb : b ∉ bs := (List.nodup_cons.1 hnd).1
    rcases ih (List.nodup_cons.1 hnd).2 hi with hz | ⟨h', a', bs', htr, hi'⟩
    · exact .inl hz
    let a := Function.update a' b (rAns r₁ r₂ r₃)
    have hagree : ∀ b' ∈ bs, a b' = a' b' := fun b' hb' ↦
      Function.update_of_ne (fun e ↦ hnb (by rw [← e]; exact hb')) _ _
    have hab : a b = rAns r₁ r₂ r₃ := Function.update_self _ _ _
    have hyb : yq π inp a b = tout π (inState (inp b)) r₁ r₂ r₃ := by
      simp only [yq, hab]
      rfl
    have hy' : hit (yq π inp a b) = false := by rw [hyb]; exact hy
    refine .inr ⟨h', a, bs', ?_, ?_⟩
    · have hg : grindR hit (yq π inp a) (b :: bs) =
          (b, yq π inp a b) :: grindR hit (yq π inp a') bs := by
        simp only [grindR, hy', Bool.false_eq_true, ↓reduceIte]
        rw [grindR_congr hit (read := yq π inp a) (read' := yq π inp a') fun b' hb' ↦ by
          simp only [yq, hagree b' hb']]
      rw [hg, hyb, htr]
    · have hsc : scanCalls π inp hit a (b :: bs) =
          (inState (inp b), rAns r₁ r₂ r₃) :: scanCalls π inp hit a' bs := by
        simp only [scanCalls, hy', Bool.false_eq_true, ↓reduceIte, hab,
          scanCalls_congr π inp hit hagree]
      rw [hsc, ← List.singleton_append, ← List.append_assoc]
      exact hi'

end leanSphincs.QuantumGame.Qrpm.Trial

end
