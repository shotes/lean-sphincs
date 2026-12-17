module

public import Proof.Qrom.Simulate
public import Proof.Quantum.Private.Verify
public import Proof.Quantum.InputCap.Agree
public import Proof.Spec.CountVerify

@[expose] public section

/-! # The final verifier as classical reads of the digest oracle

`verifyOC pk f` is the byte verifier of `Proof/Spec/Twin.lean` with each Keccak-256 call one
classical read of the digest oracle `H : Address → DigestResponse` at the address of the input
(`readHashes`). Verification makes no SHAKE256 call.

* **Fixed functions** (`simulateQ_verifyOC`): answering the reads by a fixed `H` returns the byte
  verifier under `publicH H`; since verification never reads a 112-byte input, this is also the
  verifier of every hash agreeing with `publicH H` off 112 bytes (`simulateQ_verifyOC_eq`), in
  particular the verifier of the detached private honest party of Q1 for all `P T R`
  (`simulateQ_verifyOC_detached`).
* **At most `920` reads** (`verifyOC_bound`): every path of `verifyOC pk f`, for any public key
  and any forgery and whatever the answers, makes at most `900 ≤ 920` reads: `1` digest, `188`
  FORS calls (`17` trees of `11` calls and the roots), and per layer one digit hash, at most
  `225 = 40 · 15 - 375` chain steps, one public-key compression and `5`, `5`, `20` tree nodes.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom

/-! ### Lifting generic computations through a fixed answer function -/

section Lift

variable {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Id) {α β γ : Type}

/-- The computation `x`, its reads answered by `impl`, returns the value of `y`. -/
def Lifts (x : OracleComp spec α) (y : Id α) : Prop := simulateQ impl x = y

variable {impl}

theorem Lifts.of_pure (a : α) : Lifts impl (pure a) (pure a) := by
  simp only [Lifts, simulateQ_pure]

theorem Lifts.bind {x : OracleComp spec α} {y : Id α} {f : α → OracleComp spec β} {g : α → Id β}
    (hx : Lifts impl x y) (hf : ∀ a, Lifts impl (f a) (g a)) : Lifts impl (x >>= f) (y >>= g) := by
  unfold Lifts at *
  rw [simulateQ_bind, hx]
  exact congrArg (y >>= ·) (funext hf)

theorem Lifts.map {x : OracleComp spec α} {y : Id α} (hx : Lifts impl x y) (f : α → β) :
    Lifts impl (f <$> x) (f <$> y) := by
  unfold Lifts at *
  rw [simulateQ_map, hx]

theorem Lifts.ite {c : Prop} {_ : Decidable c} {x x' : OracleComp spec α} {y y' : Id α}
    (h : Lifts impl x y) (h' : Lifts impl x' y') :
    Lifts impl (if c then x else x') (if c then y else y') := by
  split <;> assumption

theorem Lifts.mapM {f : γ → OracleComp spec β} {g : γ → Id β} (h : ∀ a, Lifts impl (f a) (g a))
    (l : List γ) : Lifts impl (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ Lifts.of_pure _

theorem Lifts.foldlM {f : β → γ → OracleComp spec β} {g : β → γ → Id β}
    (h : ∀ s a, Lifts impl (f s a) (g s a)) (l : List γ) (s : β) :
    Lifts impl (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil => exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

variable (G : Hashes (OracleComp spec)) (G' : Hashes Id)
  (hk : ∀ x, Lifts impl (G.keccak256 x) (G'.keccak256 x))
include hk

theorem lifts_th (P a x : Bytes) : Lifts impl (Gen.th G P a x) (Gen.th G' P a x) :=
  (hk _).map _

theorem lifts_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Lifts impl (Gen.chain G P layer tree leaf i value start stop)
      (Gen.chain G' P layer tree leaf i value start stop) :=
  Lifts.foldlM (fun _ _ ↦ lifts_th G G' hk _ _ _) _ _

theorem lifts_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Lifts impl (Gen.digits G P layer tree leaf M counter)
      (Gen.digits G' P layer tree leaf M counter) :=
  ((hk _).map _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_climb {node : ℕ → ℕ → Bytes → OracleComp spec Bytes}
    {node' : ℕ → ℕ → Bytes → Id Bytes} (h : ∀ z i x, Lifts impl (node z i x) (node' z i x))
    (value : Bytes) (index : ℕ) (path : List Bytes) :
    Lifts impl (Gen.climb node value index path) (Gen.climb node' value index path) :=
  Lifts.foldlM (fun _ ⟨_, _⟩ ↦ h _ _ _) _ _

theorem lifts_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    Lifts impl (Gen.wotsPkFromSig G P layer tree leaf M sig)
      (Gen.wotsPkFromSig G' P layer tree leaf M sig) :=
  (lifts_digits G G' hk _ _ _ _ _ _).bind fun _ ↦
    Lifts.ite (Lifts.of_pure _)
      ((Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain G G' hk _ _ _ _ _ _ _ _) _).bind fun _ ↦
        (lifts_th G G' hk _ _ _).map _)

theorem lifts_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    Lifts impl (Gen.forsPkFromSig G P tree leaf indices sig)
      (Gen.forsPkFromSig G' P tree leaf indices sig) :=
  (Lifts.mapM (fun ⟨⟨_, _⟩, _⟩ ↦
    (lifts_th G G' hk _ _ _).bind fun _ ↦
      lifts_climb G G' hk (fun _ _ _ ↦ lifts_th G G' hk _ _ _) _ _ _) _).bind fun _ ↦
    lifts_th G G' hk _ _ _

theorem lifts_digest (R P root m : Bytes) :
    Lifts impl (Gen.digest G R P root m) (Gen.digest G' R P root m) :=
  (hk _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    Lifts impl (Gen.verifyLayer G P index layer M sig) (Gen.verifyLayer G' P index layer M sig) := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsPkFromSig G G' hk _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => (lifts_climb G G' hk (fun _ _ _ ↦ lifts_th G G' hk _ _ _) _ _ _).map _

theorem lifts_verify (pk m sig : Bytes) :
    Lifts impl (Gen.verify G pk m sig) (Gen.verify G' pk m sig) := by
  unfold Gen.verify
  refine Lifts.ite (Lifts.of_pure _) ((lifts_digest G G' hk _ _ _ _).bind fun ⟨index, indices⟩ ↦ ?_)
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (lifts_forsPkFromSig G G' hk _ _ _ _ _).bind fun _ ↦
    (lifts_verifyLayer G G' hk _ _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => Lifts.of_pure _
      | some _ => (lifts_verifyLayer G G' hk _ _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => Lifts.of_pure _
          | some _ => (lifts_verifyLayer G G' hk _ _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => Lifts.of_pure _
              | some _ => Lifts.of_pure _

end Lift

/-! ### Counting the reads on every path -/

section Cost

variable {ι : Type} {spec : OracleSpec ι} {α β γ : Type}

/-- Every path makes at most `n` reads and every value has property `Q`. -/
def Cost (x : OracleComp spec α) (n : ℕ) (Q : α → Prop) : Prop :=
  IsTotalQueryBound x n ∧ ∀ a ∈ support x, Q a

theorem Cost.of_pure {a : α} {Q : α → Prop} (h : Q a) : Cost (pure a : OracleComp spec α) 0 Q :=
  ⟨isTotalQueryBound_zero_iff.mpr ⟨a, rfl⟩, fun b hb ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hb
    exact hb ▸ h⟩

theorem Cost.mono {x : OracleComp spec α} {n n' : ℕ} {Q Q' : α → Prop} (h : Cost x n Q)
    (hn : n ≤ n') (hQ : ∀ a, Q a → Q' a) : Cost x n' Q' :=
  ⟨h.1.mono hn, fun a ha ↦ hQ a (h.2 a ha)⟩

theorem Cost.le {x : OracleComp spec α} {n n' : ℕ} {Q : α → Prop} (h : Cost x n Q)
    (hn : n ≤ n') : Cost x n' Q :=
  ⟨h.1.mono hn, h.2⟩

/-- A value with no reads, at any budget. -/
theorem Cost.done (a : α) (n : ℕ) : Cost (pure a : OracleComp spec α) n fun _ ↦ True :=
  (Cost.of_pure (Q := fun _ ↦ True) trivial).le (Nat.zero_le n)

/-- Partial sums of nonnegative terms are monotone. -/
theorem sum_range_le (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map g).sum ≤ ((List.range b).map g).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem sum_zipIdx_snd (g : ℕ → ℕ) : ∀ (l : List Bytes) (k : ℕ),
    ((l.zipIdx k).map fun p ↦ g p.2).sum = ((List.range' k l.length).map g).sum
  | [], _ => rfl
  | a :: l, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
      List.range'_succ, sum_zipIdx_snd g l (k + 1)]

theorem Cost.bind {x : OracleComp spec α} {f : α → OracleComp spec β} {n m : ℕ} {P : α → Prop}
    {Q : β → Prop} (hx : Cost x n P) (hf : ∀ a, P a → Cost (f a) m Q) :
    Cost (x >>= f) (n + m) Q := by
  refine ⟨isTotalQueryBound_bind_of_mem_support hx.1 fun a ha ↦ (hf a (hx.2 a ha)).1, ?_⟩
  intro b hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb
  exact (hf a (hx.2 a ha)).2 b hb

theorem Cost.map {x : OracleComp spec α} {n : ℕ} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (hx : Cost x n P) (hf : ∀ a, P a → Q (f a)) : Cost (f <$> x) n Q := by
  have h := hx.bind (f := fun a ↦ (pure (f a) : OracleComp spec β)) (m := 0)
    fun a ha ↦ Cost.of_pure (hf a ha)
  rwa [bind_pure_comp, Nat.add_zero] at h

theorem Cost.ite {c : Prop} {_ : Decidable c} {x x' : OracleComp spec α} {n : ℕ} {Q : α → Prop}
    (h : c → Cost x n Q) (h' : ¬c → Cost x' n Q) : Cost (if c then x else x') n Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- `List.mapM` with a cost per element: the costs add. -/
theorem Cost.mapM {f : γ → OracleComp spec β} (c : γ → ℕ) : ∀ l : List γ,
    (∀ a ∈ l, Cost (f a) (c a) fun _ ↦ True) → Cost (l.mapM f) (l.map c).sum fun _ ↦ True
  | [], _ => Cost.of_pure trivial
  | a :: l, h => by
    simp only [List.mapM_cons, List.map_cons, List.sum_cons]
    have hl := Cost.mapM c l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    have := (h a List.mem_cons_self).bind
      (f := fun b ↦ List.mapM f l >>= fun bs ↦ (pure (b :: bs) : OracleComp spec (List β)))
      fun b _ ↦ hl.bind (f := fun bs ↦ (pure (b :: bs) : OracleComp spec (List β)))
        fun _ _ ↦ Cost.of_pure (Q := fun _ ↦ True) trivial
    simpa using this

/-- `List.foldlM` with one cost per element. -/
theorem Cost.foldlM {f : β → γ → OracleComp spec β} {k : ℕ}
    (h : ∀ s a, Cost (f s a) k fun _ ↦ True) : ∀ (l : List γ) (s : β),
    Cost (l.foldlM f s) (l.length * k) fun _ ↦ True
  | [], _ => by simpa using Cost.of_pure trivial
  | a :: l, s => by
    simp only [List.foldlM_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact (h s a).bind fun b _ ↦ Cost.foldlM h l b

variable (G : Hashes (OracleComp spec))
  (hk : ∀ x, Cost (G.keccak256 x) 1 fun _ ↦ True)
include hk

theorem cost_th (P a x : Bytes) : Cost (Gen.th G P a x) 1 fun _ ↦ True :=
  (hk _).map _ fun _ _ ↦ trivial

theorem cost_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Cost (Gen.chain G P layer tree leaf i value start stop) (stop - start) fun _ ↦ True := by
  unfold Gen.chain
  have h := Cost.foldlM (f := fun v j ↦ Gen.th G P (adrs layer tree CHAIN leaf i j) v)
    (fun _ _ ↦ cost_th G hk _ _ _) (List.range' start (stop - start)) value
  rw [List.length_range', Nat.mul_one] at h
  exact h

theorem cost_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Cost (Gen.digits G P layer tree leaf M counter) 1
      fun x ↦ x.length = V ∧ ∀ a ∈ x, a ≤ 15 := by
  unfold Gen.digits
  refine Cost.le (n := 1 + 0) ?_ le_rfl
  refine Cost.bind ((hk _).map (Q := fun _ ↦ True) toNat fun _ _ ↦ trivial) fun h _ ↦
    Cost.of_pure ⟨by simp, ?_⟩
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem cost_climb {node : ℕ → ℕ → Bytes → OracleComp spec Bytes}
    (h : ∀ z i x, Cost (node z i x) 1 fun _ ↦ True) (value : Bytes) (index : ℕ)
    (path : List Bytes) : Cost (Gen.climb node value index path) path.length fun _ ↦ True := by
  unfold Gen.climb
  have := Cost.foldlM (f := fun value (p : Bytes × ℕ) ↦ node (p.2 + 1) (index / 2 ^ (p.2 + 1))
      (if index / 2 ^ p.2 % 2 = 0 then value ++ p.1 else p.1 ++ value))
    (fun _ _ ↦ h _ _ _) path.zipIdx value
  rw [List.length_zipIdx, Nat.mul_one] at this
  exact this

theorem cost_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes)
    (hs : sig.length ≤ 4 + V * N) :
    Cost (Gen.wotsPkFromSig G P layer tree leaf M sig) (1 + (225 + 1)) fun _ ↦ True := by
  unfold Gen.wotsPkFromSig
  refine (cost_digits G hk _ _ _ _ _ _).bind fun x ⟨hxl, hx⟩ ↦ ?_
  refine Cost.ite (fun _ ↦ Cost.done _ _) fun hsum ↦ ?_
  have hsum : x.sum = T := not_not.mp hsum
  have hcl : (chunks (sig.drop 4) N).length ≤ V :=
    leanSphincs.Quantum.InputCap.chunks_length_le (by decide)
      (by rw [List.length_drop]; omega)
  have hch := Cost.mapM (f := fun p : Bytes × ℕ ↦ Gen.chain G P layer tree leaf p.2 p.1
      (x.getD p.2 0) (W - 1)) (fun p ↦ W - 1 - x.getD p.2 0) (chunks (sig.drop 4) N).zipIdx
    fun p _ ↦ cost_chain G hk _ _ _ _ _ _ _ _
  have hsumle : (((chunks (sig.drop 4) N).zipIdx).map fun p ↦ W - 1 - x.getD p.2 0).sum ≤ 225 := by
    have e := sum_zipIdx_snd (fun i ↦ W - 1 - x.getD i 0) (chunks (sig.drop 4) N) 0
    rw [List.range'_eq_map_range] at e
    simp only [Nat.zero_add, List.map_id'] at e
    have hfull := verify_sum_sub x hx
    have hmono := sum_range_le (fun i ↦ 15 - x.getD i 0) (hxl ▸ hcl)
    rw [hxl, hsum] at hfull
    have hW : W - 1 = 15 := rfl
    simp only [hW] at e ⊢
    have : (List.zipIdx (chunks (List.drop 4 sig) N)) = (chunks (List.drop 4 sig) N).zipIdx 0 := rfl
    rw [this, e]
    have hV : V * 15 = 600 := rfl
    have hT : T = 375 := rfl
    rw [hxl] at hmono
    omega
  exact (hch.le hsumle).bind fun ends _ ↦
    (cost_th G hk P (adrs layer tree WOTS_PK leaf) ends.flatten).map (Q := fun _ ↦ True) some
      fun _ _ ↦ trivial

theorem cost_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes)
    (hi : indices.length = K) :
    Cost (Gen.forsPkFromSig G P tree leaf indices sig) (K * (A + 1) + 1) fun _ ↦ True := by
  unfold Gen.forsPkFromSig
  have hm := Cost.mapM (f := fun p : (ℕ × Bytes) × ℕ ↦ do
      let leafHash ← Gen.forsNode G P tree leaf p.2 0 p.1.1 (p.1.2.take N)
      Gen.climb (Gen.forsNode G P tree leaf p.2) leafHash p.1.1 (chunks (p.1.2.drop N) N))
    (fun _ ↦ A + 1) (indices.zip (chunks sig ((A + 1) * N))).zipIdx fun p hp ↦ by
      have hop : p.1.2.length ≤ (A + 1) * N :=
        leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) sig _
          (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)).2
      have hc : (chunks (p.1.2.drop N) N).length ≤ A :=
        leanSphincs.Quantum.InputCap.chunks_length_le (by decide) (by
          rw [List.length_drop]
          rw [Nat.add_one_mul] at hop
          omega)
      rw [Nat.add_comm]
      exact (cost_th G hk _ _ _).bind fun _ _ ↦
        (cost_climb G hk (fun _ _ _ ↦ cost_th G hk _ _ _) _ _ _).le hc
  have hl : (indices.zip (chunks sig ((A + 1) * N))).zipIdx.length ≤ K := by
    rw [List.length_zipIdx, List.length_zip, hi]
    exact Nat.min_le_left _ _
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at hm
  exact (hm.le (Nat.mul_le_mul_right _ hl)).bind fun _ _ ↦ cost_th G hk _ _ _

theorem cost_digest (R P root m : Bytes) :
    Cost (Gen.digest G R P root m) 1 fun r ↦ r.2.length = K := by
  unfold Gen.digest
  refine Cost.mono ?_ (le_of_eq (Nat.add_zero 1)) fun _ h ↦ h
  exact (hk _).bind fun d _ ↦ Cost.of_pure (by simp)

theorem cost_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) (n : ℕ)
    (hs : sig.length ≤ 4 + V * N + n * N) :
    Cost (Gen.verifyLayer G P index layer M sig) (1 + (225 + 1) + n) fun _ ↦ True := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (cost_wotsPkFromSig G hk P layer tree leaf M _ (by
    rw [List.length_take]; exact Nat.min_le_left _ _)).bind fun r _ ↦ ?_
  rcases r with _ | pk
  · exact Cost.done _ _
  · refine ((cost_climb G hk (fun _ _ _ ↦ cost_th G hk _ _ _) _ _ _).map (Q := fun _ ↦ True) some
      fun _ _ ↦ trivial).le ?_
    exact leanSphincs.Quantum.InputCap.chunks_length_le (by decide) (by
      rw [List.length_drop]; omega)

/-- **Every path of the verifier makes at most `900` reads.** -/
theorem cost_verify (pk m sig : Bytes) : Cost (Gen.verify G pk m sig) 900 fun _ ↦ True := by
  unfold Gen.verify
  refine Cost.ite (fun _ ↦ Cost.done _ _) fun hlen ↦ ?_
  simp only [not_or, not_not] at hlen
  obtain ⟨-, -, hsig⟩ := hlen
  have hS : SIG = 20 + 17 * 11 * 20 + ((4 + 40 * 20 + 5 * 20) + (4 + 40 * 20 + 5 * 20) +
      (4 + 40 * 20 + 20 * 20)) := rfl
  refine Cost.le (n := 1 + 899) ?_ le_rfl
  refine Cost.bind (cost_digest G hk _ _ _ _) fun r hi ↦ ?_
  obtain ⟨index, indices⟩ := r
  dsimp only at hi ⊢
  rcases position index 0 with ⟨tree, leaf⟩
  refine Cost.le (n := K * (A + 1) + 1 + 711) ?_ (by decide)
  refine Cost.bind (cost_forsPkFromSig G hk _ _ _ _ _ hi) fun M0 _ ↦ ?_
  refine Cost.le (n := 1 + (225 + 1) + 5 + 479) ?_ (by decide)
  refine Cost.bind (cost_verifyLayer G hk _ _ _ _ _ 5 (by
    rw [List.length_take]; exact Nat.min_le_left _ _)) fun r0 _ ↦ ?_
  rcases r0 with _ | M1
  · exact Cost.done _ _
  refine Cost.le (n := 1 + (225 + 1) + 5 + 247) ?_ (by decide)
  refine Cost.bind (cost_verifyLayer G hk _ _ _ _ _ 5 (by
    rw [List.length_take]; exact Nat.min_le_left _ _)) fun r1 _ ↦ ?_
  rcases r1 with _ | M2
  · exact Cost.done _ _
  refine Cost.le (n := 1 + (225 + 1) + 20 + 0) ?_ (by decide)
  refine Cost.bind (cost_verifyLayer G hk _ _ _ _ _ 20 (by
    simp only [List.length_drop, hsig, hS]; decide)) fun r2 _ ↦ ?_
  rcases r2 with _ | M3
  · exact Cost.done _ _
  · exact Cost.done _ _

end Cost

/-! ### The digest oracle as read hashes -/

/-- The digest oracle `H : Address → DigestResponse` as classical reads. -/
abbrev RSpec := Address →ₒ DigestResponse

/-- Keccak-256 as one read of the digest oracle at the address of the input, read as `32`
little-endian bytes; SHAKE256 is never called by the verifier. -/
def readHashes : Hashes (OracleComp RSpec) where
  keccak256 x := (fun y ↦ bytesLE 32 ((bitsEquiv 256).symm y)) <$> liftM (RSpec.query (address x))
  shake256 _ _ := pure []

/-- **The verifier as reads of the digest oracle.** -/
def verifyOC (pk : PK) (f : QuantumGame.F) : OracleComp RSpec Bool :=
  Gen.verify readHashes pk f.1.toList f.2

/-- The byte hashes of a fixed digest function, with no SHAKE256. -/
def hHashes (H : Digests) : Hashes Id := ⟨publicH H, fun _ _ ↦ []⟩

/-- Answer the reads by a fixed digest function. -/
def answer (H : Digests) : QueryImpl RSpec Id := fun x ↦ H x

theorem lifts_readHashes (H : Digests) (x : Bytes) :
    Lifts (answer H) (readHashes.keccak256 x) ((hHashes H).keccak256 x) := by
  simp only [Lifts, readHashes, simulateQ_map, simulateQ_spec_query]
  rfl

/-- **Fixed functions.** Answering the reads by `H` gives the byte verifier under `publicH H`. -/
theorem simulateQ_verifyOC (H : Digests) (pk : PK) (f : QuantumGame.F) :
    simulateQ (answer H) (verifyOC pk f) = Gen.verify (hHashes H) pk f.1.toList f.2 :=
  lifts_verify readHashes (hHashes H) (lifts_readHashes H) _ _ _

/-- The same against any byte hashes agreeing with `publicH H` off 112-byte inputs. -/
theorem simulateQ_verifyOC_eq (H : Digests) {G : Hashes Id}
    (hs : ∀ x, (G.keccak256 x).run.length = 32)
    (ha : ∀ x : Bytes, x.length ≠ 112 → publicH H x = (G.keccak256 x).run) (pk : PK)
    (f : QuantumGame.F) :
    simulateQ (answer H) (verifyOC pk f) = (Gen.verify G pk f.1.toList f.2).run := by
  rw [simulateQ_verifyOC]
  exact Private.verify_eq (H := hHashes H) hs ha pk f.1.toList f.2

/-- **The detached private honest party of Q1** verifies as `verifyOC` at its public key,
for all private tables `P T R`. -/
theorem simulateQ_verifyOC_detached (p : Profile) (H : Digests) (P : Private.Word)
    (T : Private.Table) (R : Private.Bases) (f : QuantumGame.F) :
    simulateQ (answer H) (verifyOC (Private.detached p (publicH H) P T R).pk f) =
      (Private.detached p (publicH H) P T R).verify f := by
  have ha : ∀ x : Bytes, x.length ≠ 112 → publicH H x =
      ((Private.hashes (Private.withBases (publicH H) R) P Private.zeros T).keccak256 x).run :=
    fun x hx ↦ by
      show publicH H x = Private.withBases (publicH H) R x
      unfold Private.withBases
      rw [dite_eq_right hx]
  unfold Private.detached Private.middle honest
  dsimp only
  exact simulateQ_verifyOC_eq H
    (G := Private.hashes (Private.withBases (publicH H) R) P Private.zeros T)
    (fun x ↦ Private.length_withBases (publicH_length H) R x) ha _ f

theorem cost_readHashes (x : Bytes) : Cost (readHashes.keccak256 x) 1 fun _ ↦ True := by
  refine ⟨?_, fun _ _ ↦ trivial⟩
  show IsTotalQueryBound ((fun y ↦ bytesLE 32 ((bitsEquiv 256).symm y)) <$>
    liftM (RSpec.query (address x))) 1
  rw [map_eq_bind_pure_comp, isTotalQueryBound_query_bind_iff]
  exact ⟨Nat.one_pos, fun _ ↦ isTotalQueryBound_zero_iff.mpr ⟨_, rfl⟩⟩

/-- **At most `920` reads** on every path, for every public key and forgery. -/
theorem verifyOC_bound (pk : PK) (f : QuantumGame.F) : IsTotalQueryBound (verifyOC pk f) 920 :=
  ((cost_verify readHashes cost_readHashes pk f.1.toList f.2).1).mono (by decide)

end leanSphincs.QuantumGame.Qrom.Assembly
