module

public import Proof.Qrom.Assembly.WindowFree
public import Proof.Qrom.Assembly.CommitTarget
public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

/-!
# The owner of an address under distinct public fields

With one shared digest oracle `H` for `n` keys, the public fields `A : Fin n → Word` tag the
inputs. `owner A z` is the user whose field the bytes `Graph.unaddr z` carry: bytes `[20,40)`
of a `120`-byte input (the digest `R ‖ P ‖ root ‖ M'`), the first `20` bytes otherwise
(`field`). No address shape is assumed: a payload that is not an honest input may still parse,
and an address that encodes no short input has `unaddr z = []`, hence no owner.

For injective `A` (`owner_eq_some_iff`) every honest input of user `u` is owned by `u`:
structural cells (`owner_cell`, `owner_cellOf`), tweakable inputs with any payload not of the
digest length (`owner_tweakable`), digest inputs (`owner_digest`, `owner_digestCell`,
`owner_location`), encoding cells (`owner_encCell`) and the static trials (`owner_trialSet`).
Digest locations are tagged injectively (`location_tagged_inj`).

`pos A z` is the tagged position inverse: the owner and the position `Graph.posOf` reads off the
input (`pos_cellOf`). `Graph.posOf` alone ignores the public parameter.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged

/-! ## The parsed public field -/

/-- The public field an input carries: bytes `[20,40)` at length `120`, the first `20`
otherwise. -/
def field (x : List UInt8) : List UInt8 :=
  if x.length = 120 then (x.drop 20).take 20 else x.take 20

theorem field_prefix {F r : List UInt8} (hF : F.length = 20) (hl : (F ++ r).length ≠ 120) :
    field (F ++ r) = F := by
  rw [field, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), List.take_left' hF]

theorem field_digest {R F r : List UInt8} (hR : R.length = 20) (hF : F.length = 20)
    (hl : (R ++ F ++ r).length = 120) : field (R ++ F ++ r) = F := by
  rw [field, ite_eq_left_iff.mpr (fun h ↦ absurd hl h), List.append_assoc, List.drop_left' hR, List.take_left' hF]

variable {n : ℕ} (A : Fin n → Word)

open Classical in
/-- **The owner of an address**: the user whose public field the encoded input carries. -/
noncomputable def owner (z : Address) : Option (Fin n) :=
  if h : ∃ u, (A u).toList = field (unaddr z) then some h.choose else none

variable {A}

theorem field_of_owner {z : Address} {u : Fin n} (h : owner A z = some u) :
    (A u).toList = field (unaddr z) := by
  unfold owner at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · cases h

/-- **Owner uniqueness**: under distinct fields the owner is the user whose field is parsed. -/
theorem owner_eq_some_iff (hA : Function.Injective A) {z : Address} {u : Fin n} :
    owner A z = some u ↔ (A u).toList = field (unaddr z) := by
  refine ⟨field_of_owner, fun e ↦ ?_⟩
  have hex : ∃ v, (A v).toList = field (unaddr z) := ⟨u, e⟩
  unfold owner
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (hA (Vector.toList_inj.mp (hex.choose_spec.trans e.symm)))


/-! ## Owned inputs -/

section params

variable [Params]

theorem owner_address (hA : Function.Injective A) {x : List UInt8} (hx : x.length ≤ 842)
    {u : Fin n} (h : (A u).toList = field x) : owner A (address x) = some u :=
  (owner_eq_some_iff hA).mpr (by rw [unaddr_address hx]; exact h)

theorem owner_tweakable (hA : Function.Injective A) {u : Fin n} {P' : PublicParameter}
    (hP : bytesLE hashBytes P' = (A u).toList) (d : HashDomain) {pl : HashInput}
    (hpl : pl.length ≠ 2 * hashBytes + 38) (hlen : (tweakableHashInput P' d pl).length ≤ 842) :
    owner A (address (tweakableHashInput P' d pl)) = some u := by
  refine owner_address hA hlen ?_
  have h20 := hashBytes_eq
  have hl := tweakableHashInput_length' P' d pl
  unfold tweakableHashInput at hl ⊢
  rw [List.append_assoc, field_prefix ((bytesLE_length hashBytes P').trans h20)
    (by rw [← List.append_assoc, hl]; omega), hP]

theorem owner_digest (hA : Function.Injective A) {u : Fin n} {P' : PublicParameter}
    (hP : bytesLE hashBytes P' = (A u).toList) (root : Digest) (m : Message) (r : Randomness) :
    owner A (address (messageDigestInput P' root m r)) = some u := by
  have h20 := hashBytes_eq
  have hl := messageDigestInput_length' P' root m r
  refine owner_address hA (by omega) ?_
  unfold messageDigestInput at hl ⊢
  rw [List.append_assoc (bytesBE hashBytes r ++ bytesLE hashBytes P'),
    field_digest ((bytesBE_length hashBytes r).trans h20) ((bytesLE_length hashBytes P').trans h20)
      (by rw [← List.append_assoc, hl]; omega), hP]

theorem owner_digestCell (hA : Function.Injective A) {u : Fin n} {P' : PublicParameter}
    (hP : bytesLE hashBytes P' = (A u).toList) {root : Digest} {z : Address}
    (h : DigestCell P' root z) : owner A z = some u := by
  obtain ⟨m, r, rfl⟩ := h
  exact owner_digest hA hP root m r

theorem owner_encCell (hA : Function.Injective A) {u : Fin n} {P' : PublicParameter}
    (hP : bytesLE hashBytes P' = (A u).toList) {K : OtsKey} {z : Address}
    (h : EncCell P' K z) : owner A z = some u := by
  obtain ⟨msg, c, hm, rfl⟩ := h
  have hl := length_encInput P' K c hm
  have h20 := hashBytes_eq
  refine owner_tweakable hA hP _ ?_ (by omega)
  have hb : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
  rw [List.length_append, hb, hm]
  omega

theorem owner_cell (hA : Function.Injective A) {u : Fin n} {P' : PublicParameter}
    (hP : bytesLE hashBytes P' = (A u).toList)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (sur : Fin maxLayerHeight → Digest) (s : Act) (v : Act → DigestResponse) :
    owner A (cell P' ots fts sur s v) = some u := by
  have h20 := hashBytes_eq
  have hk := length_slots ots fts (labels sur v) s.1
  refine owner_tweakable hA hP s.1.domain ?_ (length_input_le P' ots fts sur s v)
  rw [Graph.flatMap_digests_length, h20]
  omega

end params

/-! ## The honest inputs of the profile -/

section profile

variable (p : Profile)

/-- The public parameter of a key is its public field. -/
theorem bytes_par (P : Word) (T : Table) :
    letI := p.params
    bytesLE hashBytes (par p P T) = P.toList :=
  par_bytes p P T

theorem owner_cellOf (hA : Function.Injective A) (u : Fin n) (w : @Staged.World p.params)
    (s : @Act p.params) :
    letI := p.params
    owner A (cellOf (A u) w s) = some u := by
  let _ := p.params
  exact owner_cell hA (bytes_par p (A u) (tab w)) _ _ _ s (rows w)

theorem owner_location (hA : Function.Injective A) (u : Fin n) (T : Table)
    (d : @PublicData p.params) (m : Req) (b : Base) :
    letI := p.params
    owner A (location (par p (A u) T) d m b) = some u := by
  let _ := p.params
  exact owner_digest hA (bytes_par p (A u) T) _ _ _

theorem owner_trialSet (hA : Function.Injective A) (u : Fin n) (w : @Staged.World p.params)
    {z : Address} (hz : z ∈ trialSet p (A u) w) : owner A z = some u := by
  let _ := p.params
  obtain ⟨K, -, hK⟩ := Commit.encCell_of_mem_trialAddrs _ _ hz
  exact owner_encCell hA (bytes_par p (A u) (tab w)) hK

/-- **Tagged digest locations are injective**: equal physical locations have equal users,
requests and bases, whatever the roots. -/
theorem location_tagged_inj (hA : Function.Injective A) {u v : Fin n} {T T' : Table}
    {d d' : @PublicData p.params} {m m' : Req} {b b' : Base}
    (h : letI := p.params; location (par p (A u) T) d m b = location (par p (A v) T') d' m' b') :
    u = v ∧ m = m' ∧ b = b' := by
  let _ := p.params
  have hi := location_len (par p (A u) T) d m b
  have hj := location_len (par p (A v) T') d' m' b'
  unfold location at h
  obtain ⟨hp, -, hm, hb⟩ :=
    digestAddr_injective (address_inj (hi.trans_le (by decide)) (hj.trans_le (by decide)) h)
  refine ⟨hA (Vector.toList_inj.mp ?_), ?_, hb⟩
  · rw [← bytes_par p (A u) T, ← bytes_par p (A v) T', hp]
  · rw [← leanSphincs.Quantum.Codec.reqOf_decMessage m,
      ← leanSphincs.Quantum.Codec.reqOf_decMessage m']
    exact congrArg leanSphincs.Quantum.Codec.reqOf hm

end profile

/-! ## The tagged position inverse -/

/-- **The tagged position** an address names: its owner and the position read off the input. -/
noncomputable def pos [Params] (A : Fin n → Word) (z : Address) : Option (Fin n × Act) :=
  (owner A z).bind fun u ↦ (posOf z).map (u, ·)

theorem pos_eq [Params] {z : Address} {u : Fin n} {s : Act} (ho : owner A z = some u)
    (hs : posOf z = some s) : pos A z = some (u, s) := by
  rw [pos, ho, Option.bind_some, hs, Option.map_some]

/-- **The left inverse at the honest cells**, for every value assignment. -/
theorem pos_cellOf (p : Profile) (hA : Function.Injective A) (u : Fin n)
    (w : @Staged.World p.params) (s : @Act p.params) :
    letI := p.params
    pos A (cellOf (A u) w s) = some (u, s) := by
  let _ := p.params
  exact pos_eq (owner_cellOf p hA u w s) (posOf_cellOf (A u) w s)

theorem mem_pos [Params] {z : Address} {us : Fin n × Act} (h : pos A z = some us) :
    owner A z = some us.1 ∧ posOf z = some us.2 := by
  unfold pos at h
  cases ho : owner A z with
  | none => rw [ho] at h; cases h
  | some u =>
    rw [ho, Option.bind_some] at h
    cases hs : posOf z with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs, Option.map_some] at h
      cases h
      exact ⟨rfl, rfl⟩

end leanSphincs.QuantumGame.Multi.Shared

end
