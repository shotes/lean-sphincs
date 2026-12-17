module

public import Proof.Quantum.Stopped.Publish
public import Proof.Quantum.Hybrid.Mismatch

@[expose] public section

/-!
# One user's stage in the global memory

`n` local template programs share one hardwired register. The hidden coordinates of all users
are `Fin n × S` with values `TagVal D (u, s) = D s`; the memory is one disclosed set
`Finset (Fin n × S)` and one inner memory per user, `Fin n → M`. User `u`'s view of a global
memory (`view u`) is the preimage of the disclosed set under `(u, ·)` and the inner memory at `u`;
a local memory is written back (`store u`) by adding its disclosed set tagged by `u` and updating
only the inner memory at `u`. Other users' inner memories are never touched.

* `tagLens u`: a local template becomes a global one. Sponge ports stay, a read updates the
  global memory through `view u`/`store u` (`tagRead`), a program port programs the same physical
  cell with its dependency reads tagged by `u` (`tagProg`, `need_tagProg`), a reveal of `T`
  reveals `T.map (tagEmb u)`. The results are read back through `view u`.
* `recLens u`: the same on realized programs; a record of `T` records its image.
* `realizeT_liftT`: realizing the lifted template at global values is lifting the local
  realization at the user's values (`localVals`).
* Charges transfer (`isChargeBound_liftR`, `isChargeBound_realizeT_liftT`), as do `Disc`
  (`disc_liftT`), `KeepsLab` (`keepsLab_liftT`) and the memory/record erasure
  (`dropRec_liftR`, `Erases.liftT`).
-/

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor

universe u v w

section data

variable {n : ℕ} {S : Type} {D : S → Type} {M : Type}

/-- The coordinates of one user inside the global coordinates. -/
def tagEmb (u : Fin n) : S ↪ Fin n × S := ⟨(u, ·), Prod.mk_right_injective u⟩

variable (D) in
/-- The values of the global coordinates: those of the local coordinate. -/
abbrev TagVal : Fin n × S → Type := fun c ↦ D c.2

/-- The local values of one user. -/
def localVals (v : (c : Fin n × S) → TagVal D c) (u : Fin n) : (s : S) → D s := fun s ↦ v (u, s)

/-- The global memory: the disclosed tagged coordinates and one inner memory per user. -/
abbrev GMem (n : ℕ) (S M : Type) := Finset (Fin n × S) × (Fin n → M)

/-- **User `u`'s view** of the global memory. -/
noncomputable def view (u : Fin n) (g : GMem n S M) : Finset S × M :=
  (g.1.preimage (Prod.mk u) fun _ _ _ _ h ↦ Prod.mk_right_injective u h, g.2 u)

theorem mem_view {u : Fin n} {g : GMem n S M} {s : S} : s ∈ (view u g).1 ↔ (u, s) ∈ g.1 := by
  dsimp only [view]
  exact Finset.mem_preimage

variable [DecidableEq S]

/-- **Write back a local memory of user `u`**: its disclosed set is added under the tag `u`,
only the inner memory of `u` changes. -/
def store (u : Fin n) (l : Finset S × M) (g : GMem n S M) : GMem n S M :=
  (g.1 ∪ l.1.map (tagEmb u), Function.update g.2 u l.2)

theorem view_store (u : Fin n) (l : Finset S × M) (g : GMem n S M) (h : (view u g).1 ⊆ l.1) :
    view u (store u l g) = l := by
  refine Prod.ext (Finset.ext fun s ↦ ?_) (by exact Function.update_self u l.2 g.2)
  rw [mem_view]
  simp only [store, Finset.mem_union, Finset.mem_map, tagEmb, Function.Embedding.coeFn_mk,
    Prod.mk.injEq, true_and, exists_eq_right]
  exact ⟨fun h' ↦ h'.elim (fun hg ↦ h (mem_view.mpr hg)) id, Or.inr⟩

theorem view_store_ne {u u' : Fin n} (hu : u' ≠ u) (l : Finset S × M) (g : GMem n S M) :
    view u' (store u l g) = view u' g := by
  refine Prod.ext (Finset.ext fun s ↦ ?_) (by exact Function.update_of_ne hu l.2 g.2)
  rw [mem_view, mem_view]
  simp only [store, Finset.mem_union, Finset.mem_map, tagEmb, Function.Embedding.coeFn_mk,
    Prod.mk.injEq, or_iff_left_iff_imp]
  rintro ⟨_, _, rfl, _⟩
  exact absurd rfl hu

/-- A memory update of user `u` on the global memory. -/
noncomputable def tagUpd {V : Type} (u : Fin n) (upd : Finset S × M → Option V → Finset S × M) :
    GMem n S M → Option V → GMem n S M :=
  fun g o ↦ store u (upd (view u g) o) g

theorem tagUpd_label {V : Type} (u : Fin n) (upd : Finset S × M → Option V → Finset S × M)
    (g : GMem n S M) (o : Option V) : g.1 ⊆ (tagUpd u upd g o).1 :=
  Finset.subset_union_left

theorem tagUpd_keeps {V : Type} (u : Fin n) {upd : Finset S × M → Option V → Finset S × M}
    (h : ∀ m o, (upd m o).1 = m.1) (g : GMem n S M) (o : Option V) :
    (tagUpd u upd g o).1 = g.1 := by
  refine Finset.union_eq_left.mpr fun c hc ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hc
  rw [h] at hs
  exact mem_view.mp hs

/-- The values of the tagged coordinates of `T`, read as values of `T`. -/
def untagVals (u : Fin n) {T : Finset S} (r : RevealVals (TagVal (n := n) D) (T.map (tagEmb u))) :
    RevealVals D T :=
  fun s ↦ r ⟨(u, s.1), Finset.mem_map_of_mem _ s.2⟩

theorem untagVals_restrictTo (u : Fin n) (T : Finset S) (v : (c : Fin n × S) → TagVal D c) :
    untagVals u (restrictTo (T.map (tagEmb u)) v) = restrictTo T (localVals v u) :=
  rfl

end data

section ports

variable {X Z : Type} {n : ℕ} {S : Type} [DecidableEq S] {D : S → Type} {M : Type}

/-- **A read of user `u`** on the global memory. -/
noncomputable def tagRead (u : Fin n) : HwRead X Z (Finset S × M) → HwRead X Z (GMem n S M)
  | .readH z upd => .readH z (tagUpd u upd)
  | .readK x upd => .readK x (tagUpd u upd)
  | .readK' x upd => .readK' x (tagUpd u upd)

theorem readMono_tagRead [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (u : Fin n)
    (c : HwRead X Z (Finset S × M)) : ReadMono (memLab X Z (Fin n × S) (Fin n → M)) (tagRead u c) := by
  cases c <;> exact fun _ g o ↦ tagUpd_label u _ g o

theorem readKeeps_tagRead [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (u : Fin n)
    {c : HwRead X Z (Finset S × M)} (h : ReadKeeps c) : ReadKeeps (tagRead u c) := by
  cases c <;> exact fun g o ↦ tagUpd_keeps u h g o

/-- **A program port of user `u`**: the same physical cell and value, its dependency reads
tagged by `u`. -/
def tagProg (u : Fin n) : LazyProg X Z S D → LazyProg X Z (Fin n × S) (TagVal D)
  | .programH T c => .programH (T.map (tagEmb u)) fun r ↦ c (untagVals u r)
  | .programK T c => .programK (T.map (tagEmb u)) fun r ↦ c (untagVals u r)
  | .programK' T c => .programK' (T.map (tagEmb u)) fun r ↦ c (untagVals u r)

/-- **The dependency reads are tagged.** -/
theorem need_tagProg (u : Fin n) (p : LazyProg X Z S D) :
    (tagProg u p).need = p.need.map (tagEmb u) := by
  cases p <;> rfl

/-- **The same physical cell**: the lifted port realizes, at global values, the local port at
the user's values. -/
theorem realize_tagProg (u : Fin n) (p : LazyProg X Z S D) (v : (c : Fin n × S) → TagVal D c) :
    (tagProg u p).realize v = p.realize (localVals v u) := by
  cases p <;> rfl

end ports

section lens

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S : Type} [DecidableEq S] {D : S → Type} {M : Type}
  {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z (Fin n × S) (TagVal D) → Prop}
  {L : LocalSig.{u, v}}

/-- The global template signature. -/
abbrev TagSpec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (n : ℕ)
    {S : Type} (D : S → Type) (M : Type) (good' : LazyProg X Z (Fin n × S) (TagVal D) → Prop) :=
  tmplSpec X Z (Fin n × S) (TagVal D) (Fin n → M) good'

/-- The global signature of realized programs. -/
abbrev TagRecSpec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (n : ℕ)
    (S M : Type) :=
  recHwSpec X Z (Fin n × S) (Fin n → M)

/-- The port of user `u` in the global template signature. -/
noncomputable def tagPort (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p)) :
    (tmplSpec X Z S D M good).Port → (TagSpec X Z n D M good').Port
  | .inl (.inl (.inl i)) => .inl (.inl (.inl i))
  | .inl (.inl (.inr c)) => .inl (.inl (.inr ⟨tagRead u c.1, readMono_tagRead u c.1⟩))
  | .inl (.inr p) => .inl (.inr ⟨tagProg u p.1, hg _ p.2⟩)
  | .inr T => .inr (T.map (tagEmb u))

/-- The port of user `u` in the global signature of realized programs. -/
noncomputable def recPort (u : Fin n) : (recHwSpec X Z S M).Port → (TagRecSpec X Z n S M).Port
  | .inl (.inl (.inl i)) => .inl (.inl (.inl i))
  | .inl (.inl (.inr c)) => .inl (.inl (.inr (tagRead u c)))
  | .inl (.inr c) => .inl (.inr c)
  | .inr T => .inr (T.map (tagEmb u))

/-- **User `u`'s template inside the global template.** -/
noncomputable def tagLens (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p)) :
    Lens (QuantumComp.toIPFunctor L (tmplSpec X Z S D M good))
      (QuantumComp.toIPFunctor L (TagSpec X Z n D M good')) where
  toFunA _
    | .prim o => .prim o
    | .query i E ℓ => .query (tagPort u hg i) E (by
        rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
        · exact ℓ
        · cases c <;> exact ℓ
        · cases p <;> exact ℓ
        · exact ℓ)
  toFunB _ c := by
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, E, ℓ⟩
    · exact id
    · exact id
    · cases c <;> exact fun b ↦ ULift.up (b.down.1, view u b.down.2)
    · cases p <;> exact id
    · exact fun b ↦ ULift.up (untagVals u b.down.1, view u b.down.2)
  src_eq _ c _ := by
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, E, ℓ⟩
    · rfl
    · rfl
    · cases c <;> rfl
    · cases p <;> rfl
    · rfl

/-- **User `u`'s realized program inside the global runtime.** -/
noncomputable def recLens (u : Fin n) :
    Lens (QuantumComp.toIPFunctor L (recHwSpec X Z S M))
      (QuantumComp.toIPFunctor L (TagRecSpec X Z n S M)) where
  toFunA _
    | .prim o => .prim o
    | .query i E ℓ => .query (recPort u i) E (by
        rcases i with ((i | c) | c) | T
        · exact ℓ
        · cases c <;> exact ℓ
        · exact ℓ
        · exact ℓ)
  toFunB _ c := by
    rcases c with o | ⟨((i | c) | c) | T, E, ℓ⟩
    · exact id
    · exact id
    · cases c <;> exact fun b ↦ ULift.up (b.down.1, view u b.down.2)
    · exact id
    · exact fun b ↦ ULift.up (view u b.down)
  src_eq _ c _ := by
    rcases c with o | ⟨((i | c) | c) | T, E, ℓ⟩
    · rfl
    · rfl
    · cases c <;> rfl
    · rfl
    · rfl

variable {Ω : QReg → Type w}

/-- User `u`'s template as a global template. -/
noncomputable def liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p)) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) : QuantumComp L (TagSpec X Z n D M good') Ω A :=
  IFreeM.mapLens (tagLens u hg) y

/-- User `u`'s realized program as a global realized program. -/
noncomputable def liftR (u : Fin n) {A : QReg} (y : QuantumComp L (recHwSpec X Z S M) Ω A) :
    QuantumComp L (TagRecSpec X Z n S M) Ω A :=
  IFreeM.mapLens (recLens u) y

/-- **Realization commutes with the lift**: the lifted template realized at global values is
the lifted realization of the local template at the user's values. -/
theorem realizeT_liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    (v : (c : Fin n × S) → TagVal D c) {A : QReg} (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) :
    realizeT v (liftT u hg y) = liftR u (realizeT (localVals v u) y) := by
  induction y using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind A c next ih =>
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, E, ℓ⟩
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · cases c <;> exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · cases p <;> exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)

/-! ## Charges -/

/-- **Charges transfer**: a global ledger reading each lifted port as the local ledger reads
its port. -/
theorem isChargeBound_liftR (u : Fin n) {κ : (recHwSpec X Z S M).Port → ℕ}
    {κ' : (TagRecSpec X Z n S M).Port → ℕ} (hκ : ∀ i, κ' (recPort u i) = κ i) {A : QReg}
    {y : QuantumComp L (recHwSpec X Z S M) Ω A} {b : ℕ}
    (h : IFreeM.IsChargeBound y (portCharge κ) b) :
    IFreeM.IsChargeBound (liftR u y) (portCharge κ') b := by
  refine IFreeM.IsChargeBound.mapLens (recLens u) ?_
  have he : (fun B c ↦ portCharge κ' B ((recLens (L := L) u).toFunA B c)) = portCharge κ := by
    funext B c
    rcases c with o | ⟨((i | c) | c) | T, E, ℓ⟩
    · rfl
    · exact hκ _
    · cases c <;> exact hκ _
    · exact hκ _
    · exact hκ _
  rw [he]
  exact h

theorem isChargeBound_realizeT_liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    {κ : (recHwSpec X Z S M).Port → ℕ} {κ' : (TagRecSpec X Z n S M).Port → ℕ}
    (hκ : ∀ i, κ' (recPort u i) = κ i) (v : (c : Fin n × S) → TagVal D c) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} {b : ℕ}
    (h : IFreeM.IsChargeBound (realizeT (localVals v u) y) (portCharge κ) b) :
    IFreeM.IsChargeBound (realizeT v (liftT u hg y)) (portCharge κ') b := by
  rw [realizeT_liftT]
  exact isChargeBound_liftR u hκ h

/-- The scalar clock of the global runtime reads every lifted port as the local clock. -/
theorem extCls_recPort [Fintype M] [DecidableEq M] (u : Fin n) (i : (recHwSpec X Z S M).Port) :
    extCls X Z (GMem n S M) (recSpec (Fin n × S) (Fin n → M)) (recPort u i) =
      extCls X Z (Finset S × M) (recSpec S M) i := by
  rcases i with ((i | c) | c) | T
  · rfl
  · cases c <;> rfl
  · rfl
  · rfl

/-! ## Disclosure and labels -/

theorem tmplNeed_tagPort (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    (i : (tmplSpec X Z S D M good).Port) :
    tmplNeed good' (tagPort u hg i) = (tmplNeed good i).map (tagEmb u) := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
  · rfl
  · rfl
  · exact need_tagProg u p
  · rfl

theorem tmplGain_tagPort (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    (i : (tmplSpec X Z S D M good).Port) :
    tmplGain good' (tagPort u hg i) = (tmplGain good i).map (tagEmb u) := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T <;> rfl

/-- **The lift reveals before it programs**, from every global record containing the tagged
local record. -/
theorem disc_liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p)) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} {T : Finset S} (hy : Disc y T)
    {T' : Finset (Fin n × S)} (hT : T.map (tagEmb u) ⊆ T') : Disc (liftT u hg y) T' := by
  induction y using IFreeM.inductionOn generalizing T T' with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    rcases c with o | ⟨i, E, ℓ⟩
    · exact ⟨Finset.empty_subset _, fun b ↦ ih _ (hy.2 _) (by
        simpa [cmdGain] using hT.trans Finset.subset_union_left)⟩
    · have hn : cmdNeed good' ((tagLens (L := L) u hg).toFunA A (.query i E ℓ)) =
          (tmplNeed good i).map (tagEmb u) := tmplNeed_tagPort u hg i
      have hgn : cmdGain good' ((tagLens (L := L) u hg).toFunA A (.query i E ℓ)) =
          (tmplGain good i).map (tagEmb u) := tmplGain_tagPort u hg i
      refine ⟨?_, fun b ↦ ?_⟩
      · exact (show cmdNeed good' ((tagLens (L := L) u hg).toFunA A (.query i E ℓ)) ⊆ T' from
          hn ▸ (Finset.map_subset_map.mpr hy.1).trans hT)
      · have hb := ih ((tagLens (L := L) u hg).toFunB A (.query i E ℓ) b)
          (hy.2 ((tagLens (L := L) u hg).toFunB A (.query i E ℓ) b))
          (T' := T' ∪ cmdGain good' ((tagLens (L := L) u hg).toFunA A (.query i E ℓ))) (by
            rw [hgn, Finset.map_union]
            exact Finset.union_subset_union hT subset_rfl)
        rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
        · exact hb
        · cases c <;> exact hb
        · cases p <;> exact hb
        · exact hb

theorem portKeeps_tagPort (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    {i : (tmplSpec X Z S D M good).Port} (h : portKeeps good i) :
    portKeeps good' (tagPort u hg i) := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
  · trivial
  · exact readKeeps_tagRead u h
  · trivial
  · trivial

/-- **The lift keeps the label.** -/
theorem keepsLab_liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p)) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} (hy : KeepsLab y) :
    KeepsLab (liftT u hg y) := by
  induction y using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    rcases c with o | ⟨i, E, ℓ⟩
    · exact ⟨trivial, fun b ↦ ih _ (hy.2 _)⟩
    · refine ⟨portKeeps_tagPort u hg hy.1, fun b ↦ ?_⟩
      have hb := ih ((tagLens (L := L) u hg).toFunB A (.query i E ℓ) b)
        (hy.2 ((tagLens (L := L) u hg).toFunB A (.query i E ℓ) b))
      rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
      · exact hb
      · cases c <;> exact hb
      · cases p <;> exact hb
      · exact hb

end lens

/-! ## The memory and record erasure -/

section erase

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S : Type} [DecidableEq S] {D : S → Type} {M : Type}
  {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z (Fin n × S) (TagVal D) → Prop}

/-- **Erasing the memory and records of a lifted program** gives the erasure of the local
program: reads lose their (tagged) updates, records disappear, cells are the same. -/
theorem dropRec_liftR (u : Fin n) {Ω : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A}
    {z : QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A} (h : DropRec S x z) :
    DropRec (Fin n × S) (liftR u x) z := by
  induction h with
  | pure y => exact DropRec.pure y
  | @prim A o k k' _ ih =>
    exact DropRec.prim (M := Fin n → M) o (k := fun b ↦ liftR u (k b)) (k' := k') ih
  | @sponge A i E ℓ k k' _ ih =>
    exact DropRec.sponge (M := Fin n → M) i E ℓ (k := fun r ↦ liftR u (k r)) (k' := k') ih
  | @readH A z upd E ℓ k k' _ ih =>
    exact DropRec.readH z (tagUpd u upd) E ℓ (k := fun r ↦ liftR u (k (r.1, view u r.2)))
      (k' := k') fun o p ↦ ih o (view u p)
  | @readK A x upd E ℓ k k' _ ih =>
    exact DropRec.readK x (tagUpd u upd) E ℓ (k := fun r ↦ liftR u (k (r.1, view u r.2)))
      (k' := k') fun o p ↦ ih o (view u p)
  | @readK' A x upd E ℓ k k' _ ih =>
    exact DropRec.readK' x (tagUpd u upd) E ℓ (k := fun r ↦ liftR u (k (r.1, view u r.2)))
      (k' := k') fun o p ↦ ih o (view u p)
  | @prog A c E ℓ k k' _ ih =>
    exact DropRec.prog (M := Fin n → M) c E ℓ (k := fun r ↦ liftR u (k r)) (k' := k') ih
  | @record A T E ℓ e he k y _ ih =>
    exact DropRec.record (T.map (tagEmb u)) E ℓ e he (k := fun r ↦ liftR u (k (view u r)))
      (y := y) fun r ↦ ih (view u r)

variable {A B : QReg} {α : Type} {Lw : Hw X Z}

/-- **The erasure projection**: a lifted stage erases to whatever the local stage erases to, at
global values whose restriction to the user are the local values. -/
theorem Erases.liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    {v : (c : Fin n × S) → TagVal D c} {x : QComp (tmplSpec X Z S D M good) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Stopped.Erases Lw (localVals v u) x y) :
    Stopped.Erases Lw v (Multi.liftT u hg x) y := by
  obtain ⟨z, hz, hd⟩ := h
  refine ⟨z, ?_, hd⟩
  exact (congrArg (DropRec (Fin n × S) · z) (realizeT_liftT u hg v x)).mpr (dropRec_liftR u hz)

end erase

end leanSphincs.QuantumGame.Multi
