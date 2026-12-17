module

public import Proof.Qrpm.Assembly.JudgeCalls

@[expose] public section

/-!
# The reads of a held Keccak-256 run

A held run of `keccakProg x` on a view `V` (`heldEval`) reads, round by round, the cells the sponge
evaluation of `blocks x` reads: at every total `t` agreeing with `V` (`Fills V t`), every read of
`spongeReads π t.1 t.2.1 t.2.2 (blocks x)` is held by `V`.

* `heldStep_reads`: a held call on the state `(s.1 + b, s.2)` is the absorption step
  `absorbStep (spongePerm t π) s b`, and `V` holds the three reads `roundReads π h k k' s b`.
* `heldBy_absorbWith`: induction on `Keccak.absorbWith`, block by block (`blockBytes`).
* `heldBy_keccakProg`: **every read of a held Keccak-256 run is held by the view**.
* `heldBy_verify_calls`: the same for every byte call of a held verifier run.
* Shadow transfer: for a static overlay `F` over live databases `D` agreeing with a witness `t`
  (`Fills D t`), the reads under `overwrite F t` of a run held by any subview of `hwView F D`
  (`heldBy_keccakProg_of_sub`) are held by the shadow union `union F D`; for a physical register
  `W ⊆ F` with no contact (`heldBy_keccakProg_shadow`) they are also held by the physical union
  (`heldBy_keccakProg_physical`): the uninstalled cells of `F` are never read.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Shadow Spec Private Stopped

theorem exists_heldEval_of_bind {α β : Type} {π : Equiv.Perm (X × Z)} {V : DbReg X Z}
    {p : PermProg α} {f : α → PermProg β} {b : β} (h : heldEval π V (p >>= f) = some b) :
    ∃ a, heldEval π V p = some a := by
  rw [heldEval_bind] at h
  obtain ⟨a, ha, -⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, ha⟩

/-- **A held round**: the held call on `(s.1 + b, s.2)` is the absorption step, and its three reads
are held by the view. -/
theorem heldStep_reads {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) {s r : X × Z} {b : X} (h : heldStep π V (s.1 + b, s.2) = some r) :
    r = absorbStep (spongePerm t π) s b ∧
      ∀ e ∈ roundReads π t.1 t.2.1 t.2.2 s b, e.HeldBy V.toDbs := by
  refine ⟨(heldStep_spongePerm ht h).symm, ?_⟩
  unfold heldStep at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 h
  obtain rfl := ht.2.1 _ _ ha
  obtain rfl := ht.2.2 _ _ hc
  obtain rfl := ht.1 _ _ hw
  intro e he
  simp only [roundReads, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ha
  · exact hc
  · exact hw

theorem heldEval_absorbBlockWith (π : Equiv.Perm (X × Z)) (V : DbReg X Z) (s : Model.KeccakState)
    (block : Bytes) :
    heldEval π V (Keccak.absorbBlockWith Prog.query s block) =
      (heldStep π V ((keccakStateEquiv s).1 + blockOf block, (keccakStateEquiv s).2)).bind
        fun r ↦ some (keccakStateEquiv.symm r) := by
  rw [← keccakStateEquiv_xorBlock]
  rfl

/-- **The reads of a held absorption**, block by block, appended to a held log `L`. -/
theorem heldBy_absorbWith {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) :
    ∀ (n : ℕ) (s : Model.KeccakState) (data : Bytes) (L : List (SpongeRead X Z))
      {s' : Model.KeccakState},
      heldEval π V (Keccak.absorbWith Prog.query Keccak.padFirst n s data) = some s' →
      (∀ e ∈ L, e.HeldBy V.toDbs) →
      ∀ e ∈ (((blockBytes n data).map blockOf).foldl (logStep π t.1 t.2.1 t.2.2)
        (keccakStateEquiv s, L)).2, e.HeldBy V.toDbs
  | 0, s, data, L, s', h, hL => by
    intro e he
    rw [blockBytes, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at he
    change heldEval π V (Keccak.absorbBlockWith Prog.query s
      (Keccak.padBlock Keccak.padFirst data)) = some s' at h
    rw [heldEval_absorbBlockWith] at h
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_append.1 he with he | he
    · exact hL e he
    · exact (heldStep_reads ht hr).2 e he
  | n + 1, s, data, L, s', h, hL => by
    intro e he
    change heldEval π V (Keccak.absorbBlockWith Prog.query s (data.take Keccak.rate) >>=
      fun st ↦ Keccak.absorbWith Prog.query Keccak.padFirst n st (data.drop Keccak.rate)) =
        some s' at h
    rw [heldEval_bind, heldEval_absorbBlockWith] at h
    obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, hst⟩ := Option.bind_eq_some_iff.1 hst
    obtain rfl := Option.some_inj.1 hst
    obtain ⟨hr1, hr2⟩ := heldStep_reads ht hr
    rw [blockBytes, List.map_cons, List.foldl_cons] at he
    have e1 : logStep π t.1 t.2.1 t.2.2 (keccakStateEquiv s, L) (blockOf (data.take Keccak.rate)) =
        (keccakStateEquiv (keccakStateEquiv.symm r),
          L ++ roundReads π t.1 t.2.1 t.2.2 (keccakStateEquiv s)
            (blockOf (data.take Keccak.rate))) := by
      rw [Equiv.apply_symm_apply, hr1]
      rfl
    rw [e1] at he
    exact heldBy_absorbWith ht n _ _ _ h
      (fun e he ↦ (List.mem_append.1 he).elim (hL e) (hr2 e)) e he

/-- **Every read of a held Keccak-256 run is held by the view**, at every total `t` agreeing with
the view. -/
theorem heldBy_keccakProg {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) {x d : Bytes} (h : heldEval π V (keccakProg x) = some d) :
    ∀ e ∈ spongeReads π t.1 t.2.1 t.2.2 (blocks x), e.HeldBy V.toDbs := by
  unfold keccakProg at h
  rw [map_eq_bind_pure_comp] at h
  obtain ⟨dg, hdg⟩ := exists_heldEval_of_bind h
  unfold Keccak.keccak256With at hdg
  obtain ⟨st, hst⟩ := exists_heldEval_of_bind hdg
  intro e he
  unfold spongeReads blocks at he
  rw [← keccakStateEquiv_zero] at he
  exact heldBy_absorbWith ht _ _ _ [] hst (fun _ h ↦ (List.not_mem_nil h).elim) e he

/-- **Every read of every byte call of a held verifier run is held by the view.** -/
theorem heldBy_verify_calls {π : Equiv.Perm (X × Z)} {V : DbReg X Z} {t : SpongeKeys X Z}
    (ht : Fills V t) (P : Word) (T : Table) (pk : Bytes) (f : QuantumGame.F) {a : Bool}
    (h : heldEval π V (verifyProg P T pk f) = some a) (x : Bytes)
    (hx : ByteCalls (fun x ↦ (keccakProg x).eval (toKeccak (spongePerm t π)))
      (Gen.verify byteHashes pk f.1.toList f.2) x) :
    ∀ e ∈ spongeReads π t.1 t.2.1 t.2.2 (blocks x), e.HeldBy V.toDbs :=
  let ⟨_, hb⟩ := held_verify_calls ht P T pk f h x hx
  heldBy_keccakProg ht hb

/-! ## Transfer to the shadow union -/

/-- A read held by a view is held by every larger view. -/
theorem heldBy_toDbs_of_sub {V V' : DbReg X Z} (hV : Sub V V') {e : SpongeRead X Z}
    (h : e.HeldBy V.toDbs) : e.HeldBy V'.toDbs := by
  cases e with
  | h z a => exact hV.1 z a h
  | k x a => exact hV.2.1 x a h
  | k' x a => exact hV.2.2 x a h

/-- Total functions agreeing with a view agree with every subview. -/
theorem fills_of_sub {V V' : DbReg X Z} (hV : Sub V V') {t : SpongeKeys X Z} (ht : Fills V' t) :
    Fills V t :=
  ⟨fun z a h ↦ ht.1 z a (hV.1 z a h), fun x a h ↦ ht.2.1 x a (hV.2.1 x a h),
    fun x a h ↦ ht.2.2 x a (hV.2.2 x a h)⟩

/-- **The static overlay `F` over a witness `t` of the databases `D` fills the view of `F` over
`D`.** -/
theorem fills_overwrite {F D : DbReg X Z} {t : SpongeKeys X Z} (hD : Fills D t) :
    Fills (hwView F D) (overwrite F t) := by
  refine ⟨fun z a h ↦ ?_, fun x a h ↦ ?_, fun x a h ↦ ?_⟩
  · change (F.1 z).getD (t.1 z) = a
    change (F.1 z).or (D.1 z) = some a at h
    cases hF : F.1 z with
    | none => rw [hF] at h; exact hD.1 z a h
    | some v => rw [hF] at h; exact Option.some_inj.1 h
  · change (F.2.1 x).getD (t.2.1 x) = a
    change (F.2.1 x).or (D.2.1 x) = some a at h
    cases hF : F.2.1 x with
    | none => rw [hF] at h; exact hD.2.1 x a h
    | some v => rw [hF] at h; exact Option.some_inj.1 h
  · change (F.2.2 x).getD (t.2.2 x) = a
    change (F.2.2 x).or (D.2.2 x) = some a at h
    cases hF : F.2.2 x with
    | none => rw [hF] at h; exact hD.2.2 x a h
    | some v => rw [hF] at h; exact Option.some_inj.1 h

/-- **Reads of a run held by a subview of the overlay's view are held by the shadow union**, under
the overlay functions `overwrite F t`, for every witness `t` of the live databases. -/
theorem heldBy_keccakProg_of_sub {π : Equiv.Perm (X × Z)} {F D V : DbReg X Z}
    (hV : Sub V (hwView F D)) {t : SpongeKeys X Z} (hD : Fills D t) {x d : Bytes}
    (h : heldEval π V (keccakProg x) = some d) :
    ∀ e ∈ spongeReads π (overwrite F t).1 (overwrite F t).2.1 (overwrite F t).2.2 (blocks x),
      e.HeldBy (union F D) :=
  heldBy_keccakProg (fills_overwrite hD) (heldEval_mono hV _ h)

/-- **A physical held run reads only shadow-held cells** under the overlay functions. -/
theorem heldBy_keccakProg_shadow {π : Equiv.Perm (X × Z)} {F W D : DbReg X Z} (hs : Sub W F)
    (hc : NoContact F W D) {t : SpongeKeys X Z} (hD : Fills D t) {x d : Bytes}
    (h : heldEval π (hwView W D) (keccakProg x) = some d) :
    ∀ e ∈ spongeReads π (overwrite F t).1 (overwrite F t).2.1 (overwrite F t).2.2 (blocks x),
      e.HeldBy (union F D) :=
  heldBy_keccakProg_of_sub (sub_hwView hs hc) hD h

/-- **A physical held run reads only physically held cells** under the overlay functions: the
uninstalled cells of `F` are never read. -/
theorem heldBy_keccakProg_physical {π : Equiv.Perm (X × Z)} {F W D : DbReg X Z} (hs : Sub W F)
    (hc : NoContact F W D) {t : SpongeKeys X Z} (hD : Fills D t) {x d : Bytes}
    (h : heldEval π (hwView W D) (keccakProg x) = some d) :
    ∀ e ∈ spongeReads π (overwrite F t).1 (overwrite F t).2.1 (overwrite F t).2.2 (blocks x),
      e.HeldBy (union W D) :=
  heldBy_keccakProg (fills_of_sub (sub_hwView hs hc) (fills_overwrite hD)) h

end leanSphincs.QuantumGame.Qrpm.Judge

end
