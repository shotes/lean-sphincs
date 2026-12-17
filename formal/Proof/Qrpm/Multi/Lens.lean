module

public import Proof.Quantum.Multi.Lift

@[expose] public section

/-!
# One user's stage in the global memory, along a coordinate injection

The scalar lens `Multi.tagLens` tags **every** hidden coordinate by the user. In the QRPM
experiment the two structural key functions are shared by all users and must not be tagged. A
`Lane` of user `u` is an injection `emb : S ↪ G` of the local coordinates into the global ones and
a reading `get` of a global value at an injected coordinate as a local value. Distinct users may
share global coordinates (the keys); the memory is one disclosed set `Finset G` and one inner
memory per user, `Fin n → M`.

* `Lane.view`, `Lane.store`: the user's view of the global memory is the preimage of the disclosed
  set and the user's inner memory; writing back adds the image of the local disclosed set and
  updates only the user's inner memory (`store_other`).
* `Lane.lens`: a local template becomes a global one. Sponge ports stay, a read updates the global
  memory through `view`/`store`, a program port programs the **same physical cell** with its
  dependency reads injected (`need_prog`, `realize_prog`), a reveal of `T` reveals `T.map emb`.
* `realizeT_liftT`: realizing the lift at global values is lifting the local realization at the
  user's values `vals`.
* Charges, `Disc`, `KeepsLab`, `Legal`, the record/memory erasure and the structural unfolding of
  binds, reveals, programs and fetches transfer.
* `Erases.mono`: an erasure on a hardwiring persists on every hardwiring that programs the same
  cells to the same values (`DropsTo.mono`). This is the transport to a shared hardwiring.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor StaticWave.GraphSigner
open Stopped (Erases)

universe u v w

/-- **One user's coordinates in the global coordinates**: the user, an injection of the local
coordinates and the local reading of a global value at an injected coordinate. -/
structure Lane (n : ℕ) {S G : Type} (D : S → Type) (E : G → Type) where
  user : Fin n
  emb : S ↪ G
  get : (s : S) → E (emb s) → D s

/-- The global memory: the disclosed global coordinates and one inner memory per user. -/
abbrev JMem (n : ℕ) (G M : Type) := Finset G × (Fin n → M)

namespace Lane

section data

variable {n : ℕ} {S G : Type} {D : S → Type} {E : G → Type} {M : Type} (ι : Lane n D E)

/-- The local values of the user. -/
def vals (v : (g : G) → E g) : (s : S) → D s := fun s ↦ ι.get s (v (ι.emb s))

/-- **The user's view** of the global memory. -/
noncomputable def view (g : JMem n G M) : Finset S × M :=
  (g.1.preimage ι.emb fun _ _ _ _ h ↦ ι.emb.injective h, g.2 ι.user)

theorem mem_view {g : JMem n G M} {s : S} : s ∈ (ι.view g).1 ↔ ι.emb s ∈ g.1 := by
  dsimp only [view]
  exact Finset.mem_preimage

variable [DecidableEq G]

/-- **Write back a local memory**: its disclosed set is added along the injection, only the inner
memory of the user changes. -/
def store (l : Finset S × M) (g : JMem n G M) : JMem n G M :=
  (g.1 ∪ l.1.map ι.emb, Function.update g.2 ι.user l.2)

theorem view_store (l : Finset S × M) (g : JMem n G M) (h : (ι.view g).1 ⊆ l.1) :
    ι.view (ι.store l g) = l := by
  refine Prod.ext (Finset.ext fun s ↦ ?_) (by exact Function.update_self ι.user l.2 g.2)
  rw [mem_view]
  simp only [store, Finset.mem_union, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]
  exact ⟨fun h' ↦ h'.elim (fun hg ↦ h ((ι.mem_view).mpr hg)) id, Or.inr⟩

/-- **Other users' inner memories are untouched.** -/
theorem store_other {u : Fin n} (hu : u ≠ ι.user) (l : Finset S × M) (g : JMem n G M) :
    (ι.store l g).2 u = g.2 u := by
  exact Function.update_of_ne hu l.2 g.2

/-- A memory update of the user on the global memory. -/
noncomputable def upd {V : Type} (f : Finset S × M → Option V → Finset S × M) :
    JMem n G M → Option V → JMem n G M :=
  fun g o ↦ ι.store (f (ι.view g) o) g

theorem upd_label {V : Type} (f : Finset S × M → Option V → Finset S × M) (g : JMem n G M)
    (o : Option V) : g.1 ⊆ (ι.upd f g o).1 :=
  Finset.subset_union_left

theorem upd_keeps {V : Type} {f : Finset S × M → Option V → Finset S × M}
    (h : ∀ m o, (f m o).1 = m.1) (g : JMem n G M) (o : Option V) : (ι.upd f g o).1 = g.1 := by
  refine Finset.union_eq_left.mpr fun c hc ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hc
  change s ∈ (f (ι.view g) o).1 at hs
  rw [h] at hs
  exact (ι.mem_view).mp hs

end data

/-- The values of the injected coordinates of `T`, read as values of `T`. -/
def untag {n : ℕ} {S G : Type} {D : S → Type} {E : G → Type} (ι : Lane n D E) {T : Finset S}
    (r : RevealVals E (T.map ι.emb)) : RevealVals D T :=
  fun s ↦ ι.get s.1 (r ⟨ι.emb s.1, Finset.mem_map_of_mem _ s.2⟩)

theorem untag_restrictTo {n : ℕ} {S G : Type} {D : S → Type} {E : G → Type} (ι : Lane n D E)
    (T : Finset S) (v : (g : G) → E g) :
    ι.untag (restrictTo (T.map ι.emb) v) = restrictTo T (ι.vals v) :=
  rfl

section ports

variable {X Z : Type} {n : ℕ} {S G : Type} [DecidableEq G] {D : S → Type} {E : G → Type}
  {M : Type} (ι : Lane n D E)

/-- **A read of the user** on the global memory. -/
noncomputable def read : HwRead X Z (Finset S × M) → HwRead X Z (JMem n G M)
  | .readH z f => .readH z (ι.upd f)
  | .readK x f => .readK x (ι.upd f)
  | .readK' x f => .readK' x (ι.upd f)

theorem readMono_read [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : HwRead X Z (Finset S × M)) : ReadMono (memLab X Z G (Fin n → M)) (ι.read c) := by
  cases c <;> exact fun _ g o ↦ ι.upd_label _ g o

theorem readKeeps_read [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {c : HwRead X Z (Finset S × M)} (h : ReadKeeps c) : ReadKeeps (ι.read c) := by
  cases c <;> exact fun g o ↦ ι.upd_keeps h g o

/-- **A program port of the user**: the same physical cell and value, its dependency reads
injected. -/
def prog : LazyProg X Z S D → LazyProg X Z G E
  | .programH T c => .programH (T.map ι.emb) fun r ↦ c (ι.untag r)
  | .programK T c => .programK (T.map ι.emb) fun r ↦ c (ι.untag r)
  | .programK' T c => .programK' (T.map ι.emb) fun r ↦ c (ι.untag r)

theorem need_prog (p : LazyProg X Z S D) : (ι.prog p).need = p.need.map ι.emb := by
  cases p <;> rfl

/-- **The same physical cell.** -/
theorem realize_prog (p : LazyProg X Z S D) (v : (g : G) → E g) :
    (ι.prog p).realize v = p.realize (ι.vals v) := by
  cases p <;> rfl

end ports

section lens

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type} {E : G → Type} {M : Type}
  (ι : Lane n D E) {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z G E → Prop}
  {L : LocalSig.{u, v}}

/-- The port of the user in the global template signature. -/
noncomputable def port (hg : ∀ p, good p → good' (ι.prog p)) :
    (tmplSpec X Z S D M good).Port → (tmplSpec X Z G E (Fin n → M) good').Port
  | .inl (.inl (.inl i)) => .inl (.inl (.inl i))
  | .inl (.inl (.inr c)) => .inl (.inl (.inr ⟨ι.read c.1, ι.readMono_read c.1⟩))
  | .inl (.inr p) => .inl (.inr ⟨ι.prog p.1, hg _ p.2⟩)
  | .inr T => .inr (T.map ι.emb)

/-- The port of the user in the global signature of realized programs. -/
noncomputable def recPort : (recHwSpec X Z S M).Port → (recHwSpec X Z G (Fin n → M)).Port
  | .inl (.inl (.inl i)) => .inl (.inl (.inl i))
  | .inl (.inl (.inr c)) => .inl (.inl (.inr (ι.read c)))
  | .inl (.inr c) => .inl (.inr c)
  | .inr T => .inr (T.map ι.emb)

/-- **The user's template inside the global template.** -/
noncomputable def lens (hg : ∀ p, good p → good' (ι.prog p)) :
    Lens (QuantumComp.toIPFunctor L (tmplSpec X Z S D M good))
      (QuantumComp.toIPFunctor L (tmplSpec X Z G E (Fin n → M) good')) where
  toFunA _
    | .prim o => .prim o
    | .query i F ℓ => .query (ι.port hg i) F (by
        rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
        · exact ℓ
        · cases c <;> exact ℓ
        · cases p <;> exact ℓ
        · exact ℓ)
  toFunB _ c := by
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, F, ℓ⟩
    · exact id
    · exact id
    · cases c <;> exact fun b ↦ ULift.up (b.down.1, ι.view b.down.2)
    · cases p <;> exact id
    · exact fun b ↦ ULift.up (ι.untag b.down.1, ι.view b.down.2)
  src_eq _ c _ := by
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, F, ℓ⟩
    · rfl
    · rfl
    · cases c <;> rfl
    · cases p <;> rfl
    · rfl

/-- **The user's realized program inside the global runtime.** -/
noncomputable def recLens :
    Lens (QuantumComp.toIPFunctor L (recHwSpec X Z S M))
      (QuantumComp.toIPFunctor L (recHwSpec X Z G (Fin n → M))) where
  toFunA _
    | .prim o => .prim o
    | .query i F ℓ => .query (ι.recPort i) F (by
        rcases i with ((i | c) | c) | T
        · exact ℓ
        · cases c <;> exact ℓ
        · exact ℓ
        · exact ℓ)
  toFunB _ c := by
    rcases c with o | ⟨((i | c) | c) | T, F, ℓ⟩
    · exact id
    · exact id
    · cases c <;> exact fun b ↦ ULift.up (b.down.1, ι.view b.down.2)
    · exact id
    · exact fun b ↦ ULift.up (ι.view b.down)
  src_eq _ c _ := by
    rcases c with o | ⟨((i | c) | c) | T, F, ℓ⟩
    · rfl
    · rfl
    · cases c <;> rfl
    · rfl
    · rfl

variable {Ω : QReg → Type w}

/-- The user's template as a global template. -/
noncomputable def liftT (hg : ∀ p, good p → good' (ι.prog p)) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) :
    QuantumComp L (tmplSpec X Z G E (Fin n → M) good') Ω A :=
  IFreeM.mapLens (ι.lens hg) y

/-- The user's realized program as a global realized program. -/
noncomputable def liftR {A : QReg} (y : QuantumComp L (recHwSpec X Z S M) Ω A) :
    QuantumComp L (recHwSpec X Z G (Fin n → M)) Ω A :=
  IFreeM.mapLens ι.recLens y

/-- **Realization commutes with the lift.** -/
theorem realizeT_liftT (hg : ∀ p, good p → good' (ι.prog p)) (v : (g : G) → E g) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) :
    realizeT v (ι.liftT hg y) = ι.liftR (realizeT (ι.vals v) y) := by
  induction y using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind A c next ih =>
    rcases c with o | ⟨((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T, F, ℓ⟩
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · cases c <;> exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · cases p <;> exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih _)

/-! ## Charges -/

/-- **Charges transfer**: a global ledger reading each lifted port as the local ledger reads
its port. -/
theorem isChargeBound_liftR {κ : (recHwSpec X Z S M).Port → ℕ}
    {κ' : (recHwSpec X Z G (Fin n → M)).Port → ℕ} (hκ : ∀ i, κ' (ι.recPort i) = κ i) {A : QReg}
    {y : QuantumComp L (recHwSpec X Z S M) Ω A} {b : ℕ}
    (h : IFreeM.IsChargeBound y (portCharge κ) b) :
    IFreeM.IsChargeBound (ι.liftR y) (portCharge κ') b := by
  refine IFreeM.IsChargeBound.mapLens ι.recLens ?_
  have he : (fun B c ↦ portCharge κ' B ((ι.recLens (L := L) (M := M)).toFunA B c)) =
      portCharge κ := by
    funext B c
    rcases c with o | ⟨((i | c) | c) | T, F, ℓ⟩
    · rfl
    · exact hκ _
    · cases c <;> exact hκ _
    · exact hκ _
    · exact hκ _
  rw [he]
  exact h

theorem isChargeBound_realizeT_liftT (hg : ∀ p, good p → good' (ι.prog p))
    {κ : (recHwSpec X Z S M).Port → ℕ} {κ' : (recHwSpec X Z G (Fin n → M)).Port → ℕ}
    (hκ : ∀ i, κ' (ι.recPort i) = κ i) (v : (g : G) → E g) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} {b : ℕ}
    (h : IFreeM.IsChargeBound (realizeT (ι.vals v) y) (portCharge κ) b) :
    IFreeM.IsChargeBound (realizeT v (ι.liftT hg y)) (portCharge κ') b := by
  rw [realizeT_liftT]
  exact ι.isChargeBound_liftR hκ h

/-- The scalar clock of the global runtime reads every lifted port as the local clock. -/
theorem extCls_recPort [Fintype M] [DecidableEq M] (i : (recHwSpec X Z S M).Port) :
    extCls X Z (JMem n G M) (recSpec G (Fin n → M)) (ι.recPort i) =
      extCls X Z (Finset S × M) (recSpec S M) i := by
  rcases i with ((i | c) | c) | T
  · rfl
  · cases c <;> rfl
  · rfl
  · rfl

/-! ## Disclosure and labels -/

theorem tmplNeed_port (hg : ∀ p, good p → good' (ι.prog p)) (i : (tmplSpec X Z S D M good).Port) :
    tmplNeed good' (ι.port hg i) = (tmplNeed good i).map ι.emb := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
  · rfl
  · rfl
  · exact ι.need_prog p
  · rfl

theorem tmplGain_port (hg : ∀ p, good p → good' (ι.prog p)) (i : (tmplSpec X Z S D M good).Port) :
    tmplGain good' (ι.port hg i) = (tmplGain good i).map ι.emb := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T <;> rfl

/-- **The lift reveals before it programs**, from every global record containing the injected
local record. -/
theorem disc_liftT (hg : ∀ p, good p → good' (ι.prog p)) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} {T : Finset S} (hy : Disc y T)
    {T' : Finset G} (hT : T.map ι.emb ⊆ T') : Disc (ι.liftT hg y) T' := by
  induction y using IFreeM.inductionOn generalizing T T' with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    rcases c with o | ⟨i, F, ℓ⟩
    · exact ⟨Finset.empty_subset _, fun b ↦ ih _ (hy.2 _) (by
        simpa [cmdGain] using hT.trans Finset.subset_union_left)⟩
    · have hn : cmdNeed good' ((ι.lens (L := L) hg).toFunA A (.query i F ℓ)) =
          (tmplNeed good i).map ι.emb := ι.tmplNeed_port hg i
      have hgn : cmdGain good' ((ι.lens (L := L) hg).toFunA A (.query i F ℓ)) =
          (tmplGain good i).map ι.emb := ι.tmplGain_port hg i
      refine ⟨?_, fun b ↦ ?_⟩
      · exact (show cmdNeed good' ((ι.lens (L := L) hg).toFunA A (.query i F ℓ)) ⊆ T' from
          hn ▸ (Finset.map_subset_map.mpr hy.1).trans hT)
      · have hb := ih ((ι.lens (L := L) hg).toFunB A (.query i F ℓ) b)
          (hy.2 ((ι.lens (L := L) hg).toFunB A (.query i F ℓ) b))
          (T' := T' ∪ cmdGain good' ((ι.lens (L := L) hg).toFunA A (.query i F ℓ))) (by
            rw [hgn, Finset.map_union]
            exact Finset.union_subset_union hT subset_rfl)
        rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
        · exact hb
        · cases c <;> exact hb
        · cases p <;> exact hb
        · exact hb

theorem portKeeps_port (hg : ∀ p, good p → good' (ι.prog p))
    {i : (tmplSpec X Z S D M good).Port} (h : portKeeps good i) :
    portKeeps good' (ι.port hg i) := by
  rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
  · trivial
  · exact ι.readKeeps_read h
  · trivial
  · trivial

/-- **The lift keeps the label.** -/
theorem keepsLab_liftT (hg : ∀ p, good p → good' (ι.prog p)) {A : QReg}
    {y : QuantumComp L (tmplSpec X Z S D M good) Ω A} (hy : KeepsLab y) :
    KeepsLab (ι.liftT hg y) := by
  induction y using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    rcases c with o | ⟨i, F, ℓ⟩
    · exact ⟨trivial, fun b ↦ ih _ (hy.2 _)⟩
    · refine ⟨ι.portKeeps_port hg hy.1, fun b ↦ ?_⟩
      have hb := ih ((ι.lens (L := L) hg).toFunB A (.query i F ℓ) b)
        (hy.2 ((ι.lens (L := L) hg).toFunB A (.query i F ℓ) b))
      rcases i with ((i | ⟨c, hc⟩) | ⟨p, hp⟩) | T
      · exact hb
      · cases c <;> exact hb
      · cases p <;> exact hb
      · exact hb

end lens

/-! ## Sequencing, reveals, programs and fetches -/

section bind

universe uI uA uB uC uD

variable {I : Type uI} {P : IPFunctor.Endo.{uI, uA, uB} I} {Q : IPFunctor.Endo.{uI, uC, uD} I}

theorem cast_bind {Ω Ω' : I → Type} {i j : I} (e : i = j) (t : IFreeM Q Ω i)
    (g : ∀ s, Ω s → IFreeM Q Ω' s) : (e ▸ t).bind g = e ▸ t.bind g := by
  cases e
  rfl

/-- A lens transport commutes with sequencing. -/
theorem mapLens_bind (l : IPFunctor.Lens P Q) {Ω Ω' : I → Type} {s : I} (x : IFreeM P Ω s)
    (g : ∀ s', Ω s' → IFreeM P Ω' s') :
    (x.bind g).mapLens l = (x.mapLens l).bind fun s' y ↦ (g s' y).mapLens l := by
  induction x with
  | pure x => rfl
  | liftBind a r ih =>
    rw [IFreeM.bind_liftBind, IFreeM.mapLens_liftBind, IFreeM.mapLens_liftBind,
      IFreeM.bind_liftBind]
    congr 1
    funext d
    rw [ih, cast_bind]

end bind

section lift

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type} {E : G → Type} {M : Type}
  (ι : Lane n D E) {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z G E → Prop}
  (hg : ∀ p, good p → good' (ι.prog p))

theorem liftT_bind₂ {A B C : QReg} {α β : Type} (x : QComp (tmplSpec X Z S D M good) A B α)
    (k : α → QComp (tmplSpec X Z S D M good) B C β) :
    ι.liftT hg (x.bind k) = QuantumComp₂.bind (ι.liftT hg x) fun a ↦ ι.liftT hg (k a) := by
  refine (mapLens_bind (ι.lens hg) x _).trans ?_
  congr 1
  funext B p
  rcases p with ⟨rfl, a⟩
  rfl

theorem liftR_bind₂ {A B C : QReg} {α β : Type} (x : QComp (recHwSpec X Z S M) A B α)
    (k : α → QComp (recHwSpec X Z S M) B C β) :
    ι.liftR (QuantumComp₂.bind x k) = QuantumComp₂.bind (ι.liftR x) fun a ↦ ι.liftR (k a) := by
  refine (mapLens_bind ι.recLens x _).trans ?_
  congr 1
  funext s p
  rcases p with ⟨rfl, a⟩
  rfl

theorem liftT_pure {A : QReg} {α : Type} (a : α) :
    ι.liftT hg (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem liftT_map {A B : QReg} {α β : Type} (x : QComp (tmplSpec X Z S D M good) A B α)
    (f : α → β) :
    ι.liftT hg (QuantumComp₂.map f x) = QuantumComp₂.map f (ι.liftT hg x) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  erw [liftT_bind₂, QuantumComp₂.map_eq_bind_pure]
  rfl

/-- A framed request of a lifted signer is the lifted framed request. -/
theorem framed_liftT (sg : Stopped.Answer (tmplSpec X Z S D M good)) (m : Req) {A : QReg}
    (F : QReg) (e : A ≃ U × F) :
    Stopped.framed (fun m B ↦ ι.liftT hg (sg m B)) m F e =
      ι.liftT hg (Stopped.framed sg m F e) := by
  unfold Stopped.framed
  rw [liftT_bind₂]
  rfl

/-- **A reveal of the user** is the reveal of the injected coordinates, read back. -/
theorem liftT_revealThen {B C : QReg} {α : Type} (T : Finset S)
    (k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B C α) :
    ι.liftT hg (revealThen good T k) =
      revealThen good' (T.map ι.emb) fun r ↦ ι.liftT hg (k (ι.untag r.1, ι.view r.2)) := by
  rfl

/-- **A program port of the user** programs the same cell with injected dependency reads. -/
theorem liftT_progThen {B C : QReg} {α : Type} (p : LazyProg X Z S D) (hp : good p)
    (k : QComp (tmplSpec X Z S D M good) B C α) :
    ι.liftT hg (progThen p hp k) = progThen (ι.prog p) (hg p hp) (ι.liftT hg k) := by
  cases p <;> rfl

variable {α β : Type}

/-- A fetch of the injected coordinates. -/
def fetch (f : Fetch D α) : Fetch E α where
  need := f.need.map ι.emb
  decode r := f.decode (ι.untag r)

theorem get_fetch (f : Fetch D α) (v : (g : G) → E g) : (ι.fetch f).get v = f.get (ι.vals v) :=
  rfl

variable [Fintype M] [DecidableEq M] {B : QReg}

theorem liftT_next (f : Fetch D α) (k : α → Stage X Z D M good B β) :
    ι.liftT hg (f.next k) = (ι.fetch f).next fun a ↦ ι.liftT hg (k a) :=
  ι.liftT_revealThen hg _ _

/-- **Lifted stages are legal.** -/
theorem Legal.liftT {x : Stage X Z D M good B α} (h : Legal x) :
    Legal (ι.liftT hg x : Stage X Z E (Fin n → M) good' B α) :=
  ⟨ι.disc_liftT hg h.disc (by simp), ι.keepsLab_liftT hg h.keeps⟩

end lift

/-! ## The memory and record erasure -/

section erase

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type} {E : G → Type} {M : Type}
  (ι : Lane n D E) {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z G E → Prop}

/-- **Erasing the memory and records of a lifted program** gives the erasure of the local
program: reads lose their updates, records disappear, cells are the same. -/
theorem dropRec_liftR {Ω : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A}
    {z : QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A} (h : DropRec S x z) :
    DropRec G (ι.liftR x) z := by
  induction h with
  | pure y => exact DropRec.pure y
  | @prim A o k k' _ ih =>
    exact DropRec.prim (M := Fin n → M) o (k := fun b ↦ ι.liftR (k b)) (k' := k') ih
  | @sponge A i F ℓ k k' _ ih =>
    exact DropRec.sponge (M := Fin n → M) i F ℓ (k := fun r ↦ ι.liftR (k r)) (k' := k') ih
  | @readH A z f F ℓ k k' _ ih =>
    exact DropRec.readH z (ι.upd f) F ℓ (k := fun r ↦ ι.liftR (k (r.1, ι.view r.2)))
      (k' := k') fun o p ↦ ih o (ι.view p)
  | @readK A x f F ℓ k k' _ ih =>
    exact DropRec.readK x (ι.upd f) F ℓ (k := fun r ↦ ι.liftR (k (r.1, ι.view r.2)))
      (k' := k') fun o p ↦ ih o (ι.view p)
  | @readK' A x f F ℓ k k' _ ih =>
    exact DropRec.readK' x (ι.upd f) F ℓ (k := fun r ↦ ι.liftR (k (r.1, ι.view r.2)))
      (k' := k') fun o p ↦ ih o (ι.view p)
  | @prog A c F ℓ k k' _ ih =>
    exact DropRec.prog (M := Fin n → M) c F ℓ (k := fun r ↦ ι.liftR (k r)) (k' := k') ih
  | @record A T F ℓ e he k y _ ih =>
    exact DropRec.record (T.map ι.emb) F ℓ e he (k := fun r ↦ ι.liftR (k (ι.view r)))
      (y := y) fun r ↦ ih (ι.view r)

variable {A B : QReg} {α : Type} {Lw : Hw X Z}

/-- **The erasure projection**: a lifted stage erases to whatever the local stage erases to at the
user's values. -/
theorem Erases.liftT (hg : ∀ p, good p → good' (ι.prog p)) {v : (g : G) → E g}
    {x : QComp (tmplSpec X Z S D M good) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : Erases Lw (ι.vals v) x y) : Erases Lw v (ι.liftT hg x) y := by
  obtain ⟨z, hz, hd⟩ := h
  refine ⟨z, ?_, hd⟩
  exact (congrArg (DropRec G · z) (ι.realizeT_liftT hg v x)).mpr (ι.dropRec_liftR hz)

end erase

end Lane

/-! ## Erasure on a larger hardwiring -/

section mono

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}
  {L L' : Hw X Z}

/-- **Dropping program calls persists** on every hardwiring programming the same cells. -/
theorem DropsTo.mono (hL : ∀ c, ProgOf L c → ProgOf L' c) {Ω : QReg → Type w} {A : QReg}
    {z : QuantumComp LocalSig.instruments.{0} (hwSpec X Z M) Ω A}
    {y : QuantumComp LocalSig.instruments.{0} (hwReadSpec X Z M) Ω A}
    (h : DropsTo L z y) : DropsTo L' z y := by
  induction h with
  | pure y => exact .pure y
  | prim o _ ih => exact .prim o ih
  | query i F ℓ _ ih => exact .query i F ℓ ih
  | program c hc F ℓ e he _ ih => exact .program c (hL c hc) F ℓ e he ih

variable {S : Type} {D : S → Type} {good : LazyProg X Z S D → Prop} {v : (s : S) → D s}
  {A B : QReg} {α : Type}

/-- **An erasure persists** on every hardwiring programming the same cells. -/
theorem Erases.mono (hL : ∀ c, ProgOf L c → ProgOf L' c)
    {x : QComp (tmplSpec X Z S D M good) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : Erases L v x y) : Erases L' v x y := by
  obtain ⟨z, hz, hd⟩ := h
  exact ⟨z, hz, DropsTo.mono hL hd⟩

end mono

end leanSphincs.QuantumGame.Multi.Qrpm
