module

public import Proof.Quantum.Stopped.Scan
public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Private.Lazy
public import Proof.Quantum.Games.Average
public import Proof.Quantum.Windows.Defs
public import Proof.Quantum.Layout.Bytes

@[expose] public section

/-!
# The concrete randomizer scan as a stopped scan

The randomizer search of `Spec.Gen.randomizer` reads `H_msg` at consecutive big-endian randomizers
`be N R`; it is `grindR` over the window of `H_msg` inputs (`hmsgInput`) from the start, with the
landing test `Windows.Lands` (`randomizer_grindR`). Under a static `Windows.WindowHit` the full
`ATTEMPTS` search equals the search cut at `L` (`grindR_cutoff`, `randomizer_cutoff`), for both
profile cutoffs (`limit_le_attempts`, the automated window holding outright).

For the private game of `Private.Lazy`, the deterministic reply at base `w` is the stopped scan from
`base w` followed by a continuation `finish` of the accepted cell, `none` on exhaustion
(`reply_eq_scan_attempts`, `reply_eq_scan`). The key is the fixed honest key of `Private.detached`,
independent of the bases (`key_spec`). The addresses are injective jointly in the message and the
randomizer (`addr_inj`), and uniform private words are uniform bases (`base`, `avg_base`).
-/

namespace leanSphincs.QuantumGame.Stopped

open Spec Private leanSphincs.Quantum
open scoped ENNReal

/-! ### Generic window and scan facts -/

namespace Wire

variable {D Y : Type}

theorem window_add (addr : Base → D) (b : Base) (L n : ℕ) :
    window addr b (L + n) = window addr b L ++ window addr (b + BitVec.ofNat 160 L) n := by
  simp only [window, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

/-- A scan stopped within `ds` does not read past it. -/
theorem grindR_append {hit : Y → Bool} {read : D → Y} :
    ∀ {ds : List D} (es : List D), (∃ d ∈ ds, hit (read d) = true) →
      grindR hit read (ds ++ es) = grindR hit read ds
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | d :: ds, es, ⟨x, hx, hh⟩ => by
    rw [List.cons_append, grindR, grindR]
    cases hd : hit (read d)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hd] at hh
        exact absurd hh Bool.false_ne_true
      · simp only [Bool.false_eq_true, ↓reduceIte, grindR_append es ⟨x, hx, hh⟩]
    · rfl

/-- A window that lands within its first `L` cells reads only those. -/
theorem grindR_window_cutoff {hit : Y → Bool} {read : D → Y} {addr : Base → D} (b : Base)
    {L n : ℕ} (hLn : L ≤ n) {k : ℕ} (hk : k < L)
    (h : hit (read (addr (b + BitVec.ofNat 160 k))) = true) :
    grindR hit read (window addr b n) = grindR hit read (window addr b L) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hLn
  rw [window_add]
  exact grindR_append _ ⟨addr (b + BitVec.ofNat 160 k),
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, h⟩

/-! ### Bytes -/

theorem toNat_lt : ∀ x : Bytes, toNat x < 256 ^ x.length
  | [] => by simp [toNat]
  | c :: l => by
    have h := toNat_lt l
    have hc : c.toNat * 256 ^ l.length ≤ 255 * 256 ^ l.length :=
      Nat.mul_le_mul_right _ (by have := c.toNat_lt; omega)
    rw [Layout.toNat_cons, List.length_cons, Nat.pow_succ]
    generalize 256 ^ l.length = q at *
    omega

theorem toNat_inj : ∀ {x y : Bytes}, x.length = y.length → toNat x = toNat y → x = y
  | [], [], _, _ => rfl
  | c :: l, c' :: l', hl, h => by
    have hl' : l.length = l'.length := Nat.succ.inj hl
    rw [Layout.toNat_cons, Layout.toNat_cons, hl'] at h
    have ht := toNat_lt l
    have ht' := toNat_lt l'
    rw [hl'] at ht
    have hq : 0 < 256 ^ l'.length := Nat.pow_pos (by decide)
    have e1 : c.toNat = c'.toNat := by
      have := congrArg (· / 256 ^ l'.length) h
      simpa only [Nat.add_comm _ (toNat _), Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ht,
        Nat.div_eq_of_lt ht', Nat.zero_add] using this
    have e2 : toNat l = toNat l' := by
      have := congrArg (· % 256 ^ l'.length) h
      simpa only [Nat.add_comm _ (toNat _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht,
        Nat.mod_eq_of_lt ht'] using this
    rw [UInt8.toNat_inj.mp e1, toNat_inj hl' e2]

theorem be_toNat {x : Bytes} {w : ℕ} (hx : x.length = w) : be w (toNat x) = x := by
  refine toNat_inj (by rw [be_length, hx]) ?_
  rw [Layout.toNat_be, Nat.mod_eq_of_lt (hx ▸ toNat_lt x)]

theorem toNat_succ (b : Base) : (b.toNat + 1) % 2 ^ (8 * N) = (b + 1).toNat := by
  rw [BitVec.toNat_add]
  rfl

theorem toNat_add_ofNat (b : Base) (k : ℕ) :
    (b.toNat + k) % 2 ^ (8 * N) = (b + BitVec.ofNat 160 k).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rfl

theorem length_hmsgInput (R : ℕ) (P root m : Bytes) :
    (Windows.hmsgInput R P root m).length = N + P.length + root.length + 20 + m.length := by
  simp only [Windows.hmsgInput, List.length_append, be_length, FRAME_length]

end Wire

open Wire

/-! ### Addresses, landing test and bases -/

/-- The `H_msg` input at a randomizer base, for a fixed public pair and a request. -/
def addr (P root : Bytes) (m : Req) : Base → Bytes :=
  fun b ↦ Windows.hmsgInput b.toNat P root m.toList

/-- The landing test of a digest. -/
def hit (b : ℕ) (d : Bytes) : Bool := decide (Windows.Lands b d)

theorem toNat_word (w : Word) : toNat w.toList < 2 ^ 160 := by
  have h := toNat_lt w.toList
  rw [Vector.length_toList] at h
  exact lt_of_lt_of_eq h (by norm_num)

theorem length_be_word (x : ℕ) : (be N x).length = 20 := be_length N x

/-- A private 20-byte word is a base, big-endian. -/
def base : Word ≃ Base where
  toFun w := BitVec.ofNat 160 (toNat w.toList)
  invFun b := vec (be N b.toNat) (length_be_word b.toNat)
  left_inv w := by
    apply Vector.toList_inj.mp
    dsimp only
    rw [vec_toList, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNat_word w)]
    exact be_toNat Vector.length_toList
  right_inv b := by
    apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [BitVec.toNat_ofNat, vec_toList, Layout.toNat_be,
      Nat.mod_eq_of_lt (show b.toNat < 256 ^ N from lt_of_lt_of_eq b.isLt (by norm_num [N]))]
    exact Nat.mod_eq_of_lt b.isLt

theorem base_toNat (w : Word) : (base w).toNat = toNat w.toList := by
  change (BitVec.ofNat 160 (toNat w.toList)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (toNat_word w)

/-- A uniform private word is a uniform base. -/
theorem avg_base (f : Base → ℝ≥0∞) : avg (fun w : Word ↦ f (base w)) = avg f :=
  avg_equiv base f

theorem length_addr {P root : Bytes} (hP : P.length = N) (hr : root.length = N) (m : Req)
    (b : Base) : (addr P root m b).length = 120 := by
  rw [addr, length_hmsgInput, hP, hr, Vector.length_toList]
  rfl

/-- Addresses separate messages and randomizers for a fixed public pair. -/
theorem addr_inj {P root : Bytes} {m m' : Req} {b b' : Base}
    (h : addr P root m b = addr P root m' b') : m = m' ∧ b = b' := by
  unfold addr Windows.hmsgInput at h
  obtain ⟨h1, hm⟩ := List.append_inj' h (by simp)
  have hb := List.append_cancel_right (List.append_cancel_right (List.append_cancel_right h1))
  refine ⟨Vector.toList_inj.mp hm, BitVec.eq_of_toNat_eq ?_⟩
  exact Layout.be_inj b.isLt b'.isLt hb

theorem addr_injective (P root : Bytes) (m : Req) : Function.Injective (addr P root m) :=
  fun _ _ h ↦ (addr_inj h).2

/-! ### The randomizer search -/

/-- The digest of `Gen.digest` from the `H_msg` output. -/
def digOut (d : Bytes) : ℕ × List ℕ :=
  (Windows.digestIndex d, (List.range K).map fun c ↦ toNat (d.take 22) / 2 ^ (176 - A * (c + 1)) % 2 ^ A)

/-- The randomizer and digest of an accepted cell. -/
def out (a : Bytes × Bytes) : Bytes × ℕ × List ℕ := (a.1.take N, digOut a.2)

theorem randomizer_succ (X : Hashes Id) (sk : SecretKey) (m : Bytes) (n R : ℕ) :
    Id.run (Gen.randomizer X sk m (n + 1) R) =
      if Windows.Lands sk.b (Id.run (X.keccak256 (Windows.hmsgInput R sk.P sk.root m))) then
        some (be N R, digOut (Id.run (X.keccak256 (Windows.hmsgInput R sk.P sk.root m))))
      else Id.run (Gen.randomizer X sk m n ((R + 1) % 2 ^ (8 * N))) :=
  rfl

/-- **The concrete randomizer search is a stopped scan** of the `H_msg` window from the start. -/
theorem randomizer_grindR (X : Hashes Id) (sk : SecretKey) (m : Bytes) :
    ∀ (n : ℕ) (b : Base), Id.run (Gen.randomizer X sk m n b.toNat) =
      (accepted (hit sk.b) (grindR (hit sk.b) (fun x ↦ Id.run (X.keccak256 x))
        (window (fun c : Base ↦ Windows.hmsgInput c.toNat sk.P sk.root m) b n))).map out
  | 0, _ => rfl
  | n + 1, b => by
    rw [randomizer_succ, window_succ, grindR, accepted]
    dsimp only
    by_cases h : Windows.Lands sk.b (Id.run (X.keccak256 (Windows.hmsgInput b.toNat sk.P sk.root m)))
    · have hh : hit sk.b (Id.run (X.keccak256 (Windows.hmsgInput b.toNat sk.P sk.root m))) = true :=
        decide_eq_true h
      simp only [h, hh, ↓reduceIte, Option.map_some, out]
      rw [Windows.hmsgInput, List.append_assoc, List.append_assoc, List.append_assoc,
        List.take_left' (be_length ..)]
    · have hh : hit sk.b (Id.run (X.keccak256 (Windows.hmsgInput b.toNat sk.P sk.root m))) = false :=
        decide_eq_false h
      simp only [h, hh, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_succ]
      exact randomizer_grindR X sk m n (b + 1)

/-- The profile cutoffs lie below `ATTEMPTS`. -/
theorem limit_le_attempts (p : Profile) : limit p ≤ ATTEMPTS := by
  cases p
  · exact Nat.pow_le_pow_right (by decide) (by decide)
  · exact Nat.one_le_two_pow

/-- The automated window always holds at its cutoff. -/
theorem windowHit_limit_automated (X : Hashes Id) (P root : Bytes) :
    Windows.WindowHit X P root Profile.automated.b (limit .automated) :=
  Windows.windowHit_automated X P root

/-- **Static window cutoff**: under `WindowHit` at `L ≤ n`, the scan of `n` cells is the scan of
`L` cells. -/
theorem grindR_cutoff (X : Hashes Id) {P root : Bytes} {bits L n : ℕ}
    (hw : Windows.WindowHit X P root bits L) (hLn : L ≤ n) {m : Bytes} (hm : m.length = MSG_LEN)
    (b : Base) :
    grindR (hit bits) (fun x ↦ Id.run (X.keccak256 x))
        (window (fun c : Base ↦ Windows.hmsgInput c.toNat P root m) b n) =
      grindR (hit bits) (fun x ↦ Id.run (X.keccak256 x))
        (window (fun c : Base ↦ Windows.hmsgInput c.toNat P root m) b L) := by
  obtain ⟨k, hk, hl⟩ := (Windows.windowHit_iff X P root bits L).mp hw m hm b.toNat b.isLt
  rw [toNat_add_ofNat] at hl
  exact grindR_window_cutoff b hLn hk (decide_eq_true hl)

/-- **Static window cutoff of the search**: under `WindowHit` at `L ≤ n`, the search of `n`
attempts returns the search of `L` attempts; in particular `ATTEMPTS` and the profile cutoff. -/
theorem randomizer_cutoff (X : Hashes Id) (sk : SecretKey) {L n : ℕ}
    (hw : Windows.WindowHit X sk.P sk.root sk.b L) (hLn : L ≤ n) {m : Bytes}
    (hm : m.length = MSG_LEN) {R : ℕ} (hR : R < 2 ^ (8 * N)) :
    Id.run (Gen.randomizer X sk m n R) = Id.run (Gen.randomizer X sk m L R) := by
  have e : (BitVec.ofNat 160 R).toNat = R := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hR
  rw [← e, randomizer_grindR, randomizer_grindR, grindR_cutoff X hw hLn hm]

/-! ### The signer after the randomizer -/

/-- The signer after its randomizer search, as in `Gen.sign`. -/
def cont (X : Hashes Id) (sk : SecretKey) : Bytes × ℕ × List ℕ → Option Bytes
  | (R, index, indices) => Id.run do
    let (tree, leaf) := position index 0
    let (M, fors) ← Gen.forsSign X sk.P sk.S tree leaf indices
    let some (sig0, M) ← Gen.signLayer X sk index 0 M | pure none
    let some (sig1, M) ← Gen.signLayer X sk index 1 M | pure none
    let some (sig2, _) ← Gen.signLayer X sk index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

theorem sign_run (X : Hashes Id) (sk : SecretKey) {m : Bytes} (hm : m.length = MSG_LEN) :
    Id.run (Gen.sign X sk m) =
      (Id.run (Gen.randomizer X sk m ATTEMPTS
        (toNat ((Id.run (X.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m))).take N)))).bind
        (cont X sk) := by
  unfold Gen.sign cont
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hm))]
  generalize Gen.randomizer X sk m ATTEMPTS = rd
  generalize Gen.forsSign X sk.P sk.S = f
  generalize Gen.signLayer X sk = l
  generalize X.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m) = o
  rw [Id.run_bind, Id.run_bind]
  generalize (rd (toNat ((Id.run o).take N))).run = x
  rcases x with _ | ⟨R, index, indices⟩ <;> rfl

/-! ### The private reply -/

/-- Constant bases, used to name the fixed key and continuation. -/
def zeroBases : Bases := fun _ ↦ Vector.replicate 20 0

/-- The fixed honest secret key of `Private.detached`: the bases are not consulted. -/
def key (p : Profile) (H : Hash) (P : Word) (T : Table) : SecretKey :=
  (Gen.keygen (hashes (withBases H zeroBases) P zeros T) zeros.toList p.b).run.2

/-- The root of the fixed honest key. -/
def root (p : Profile) (H : Hash) (P : Word) (T : Table) : Bytes := (key p H P T).root

/-- The continuation of the private reply after the stopped scan; `none` on exhaustion. -/
def finish (p : Profile) (H : Hash) (P : Word) (T : Table) (o : Option (Bytes × Bytes)) : Resp :=
  o.bind fun a ↦ cont (hashes (withBases H zeroBases) P zeros T) (key p H P T) (out a)

theorem matched {H : Hash} (len : ∀ x, (H x).length = 32) (P : Word) (T : Table) (R S : Bases) :
    Matched zeros (hashes (withBases H R) P zeros T) (withBases H S) P zeros T := by
  refine ⟨fun i n hn ↦ expansion_slot P zeros T zeros i hn, ?_, length_withBases len S⟩
  intro x hx
  change withBases H R x = withBases H S x
  simp only [withBases, dite_eq_right hx]

theorem key_spec (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32) (P : Word) (T : Table)
    (R : Bases) :
    (Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b).run.2 = key p H P T ∧
      (key p H P T).S = zeros.toList ∧ (key p H P T).P = P.toList ∧
      (key p H P T).prf = zeros.toList ∧ (key p H P T).b = p.b ∧
      (key p H P T).root.length = N := by
  obtain ⟨rt, kept, sur, e1, e2, hr⟩ :=
    (matched len P T R zeroBases).keygen (p := p) (k := zeros) (expansion_keys P zeros T p zeros)
  unfold key
  rw [e1, e2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hr⟩

/-- The continuation does not consult the bases. -/
theorem cont_eq (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32) (P : Word) (T : Table)
    (R S : Bases) (r : Bytes × ℕ × List ℕ) :
    cont (hashes (withBases H R) P zeros T) (key p H P T) r =
      cont (hashes (withBases H S) P zeros T) (key p H P T) r := by
  obtain ⟨-, hS, hP, -, -, hrN⟩ := key_spec p len P T R
  have mm := matched len P T R S
  have hf : ∀ tree leaf (indices : List ℕ),
      Same (fun r : Bytes × Bytes ↦ r.1.length = N)
        (Gen.forsSign (hashes (withBases H R) P zeros T) (key p H P T).P (key p H P T).S tree leaf
          indices)
        (Gen.forsSign (hashes (withBases H S) P zeros T) (key p H P T).P (key p H P T).S tree leaf
          indices) := by
    intro tree leaf indices
    rw [hP, hS]
    exact mm.forsSign_eq tree leaf indices
  have hl : ∀ index layer (M : Bytes), M.length ≤ N →
      Same (fun r : Option (Bytes × Bytes) ↦ ∀ a, r = some a → a.2.length ≤ N)
        (Gen.signLayer (hashes (withBases H R) P zeros T) (key p H P T) index layer M)
        (Gen.signLayer (hashes (withBases H S) P zeros T) (key p H P T) index layer M) :=
    fun index layer _ hM ↦ mm.signLayer_eq hS hS hP hP rfl hrN rfl rfl rfl index layer hM
  obtain ⟨R', index, indices⟩ := r
  unfold cont
  generalize Gen.forsSign (hashes (withBases H R) P zeros T) (key p H P T).P (key p H P T).S = f
    at hf ⊢
  generalize Gen.forsSign (hashes (withBases H S) P zeros T) (key p H P T).P (key p H P T).S = f'
    at hf ⊢
  generalize Gen.signLayer (hashes (withBases H R) P zeros T) (key p H P T) = l at hl ⊢
  generalize Gen.signLayer (hashes (withBases H S) P zeros T) (key p H P T) = l' at hl ⊢
  refine congrArg Id.run (?_ : Same (fun _ ↦ True) _ _).1
  refine (hf _ _ _).bind fun mf hmf ↦ ?_
  obtain ⟨M, fors⟩ := mf
  refine (hl index 0 M hmf.le).bind fun r0 h0 ↦ ?_
  rcases r0 with _ | ⟨sig0, M0⟩
  · exact Same.pure' trivial
  refine (hl index 1 M0 (h0 _ rfl)).bind fun r1 h1 ↦ ?_
  rcases r1 with _ | ⟨sig1, M1⟩
  · exact Same.pure' trivial
  refine (hl index 2 M1 (h1 _ rfl)).bind fun r2 _ ↦ ?_
  rcases r2 with _ | ⟨sig2, M2⟩
  · exact Same.pure' trivial
  · exact Same.pure' trivial

/-- **The private reply is the stopped scan of `ATTEMPTS` cells followed by the continuation.**
The scan reads the public hash `H` at the `H_msg` inputs of the fixed honest key from `base w`. -/
theorem reply_eq_scan_attempts (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32)
    (P : Word) (T : Table) (m : Req) (w : Word) :
    Private.reply p H P T m w = finish p H P T (accepted (hit p.b)
      (grindR (hit p.b) H (window (addr P.toList (root p H P T) m) (base w) ATTEMPTS))) := by
  obtain ⟨hk, hS, hP, hprf, hb, hrN⟩ := key_spec p len P T (fun _ ↦ w)
  have e1 : Private.reply p H P T m w =
      Id.run (Gen.sign (hashes (withBases H fun _ ↦ w) P zeros T) (key p H P T) m.toList) := by
    change Id.run (Gen.sign (hashes (withBases H fun _ ↦ w) P zeros T)
      (Gen.keygen (hashes (withBases H fun _ ↦ w) P zeros T) zeros.toList p.b).run.2
        m.toList) = _
    rw [hk]
  have e2 : toNat ((Id.run ((hashes (withBases H fun _ ↦ w) P zeros T).keccak256
      ((key p H P T).prf ++ (key p H P T).P ++ FRAME ++ m.toList))).take N) = (base w).toNat := by
    rw [hprf, hP, base_toNat]
    exact congrArg toNat (withBases_prf H (fun _ ↦ w) P zeros m)
  have hg : grindR (hit p.b)
      (fun x ↦ Id.run ((hashes (withBases H fun _ ↦ w) P zeros T).keccak256 x))
      (window (fun c : Base ↦ Windows.hmsgInput c.toNat P.toList (key p H P T).root m.toList)
        (base w) ATTEMPTS) =
      grindR (hit p.b) H (window (addr P.toList (root p H P T) m) (base w) ATTEMPTS) := by
    refine grindR_congr _ fun d hd ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    have hx' : (Windows.hmsgInput (base w + BitVec.ofNat 160 i).toNat P.toList (key p H P T).root
        m.toList).length ≠ 112 := by
      rw [length_hmsgInput, hrN, Vector.length_toList, Vector.length_toList]
      decide
    have e : withBases H (fun _ ↦ w) (Windows.hmsgInput (base w + BitVec.ofNat 160 i).toNat
        P.toList (key p H P T).root m.toList) = H (Windows.hmsgInput
          (base w + BitVec.ofNat 160 i).toNat P.toList (key p H P T).root m.toList) := by
      simp only [withBases, dite_eq_right hx']
    exact e
  have hfin : ∀ o : Option (Bytes × Bytes),
      (o.map out).bind (cont (hashes (withBases H fun _ ↦ w) P zeros T) (key p H P T)) =
        finish p H P T o := by
    rintro (_ | a)
    · rfl
    · simp only [finish, Option.map_some, Option.bind_some]
      exact cont_eq p len P T (fun _ ↦ w) zeroBases (out a)
  rw [e1]
  rw [sign_run _ _ (Vector.length_toList (xs := m))]
  rw [e2]
  rw [randomizer_grindR]
  rw [hb, hP, hg]
  exact hfin _

/-- **The private reply is the stopped scan at the profile cutoff followed by the continuation**,
under the static window condition of the fixed public pair (automatic for the automated profile,
`windowHit_limit_automated`). -/
theorem reply_eq_scan (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32) (P : Word)
    (T : Table) (hw : Windows.WindowHit (hashes H P zeros T) P.toList (root p H P T) p.b (limit p))
    (m : Req) (w : Word) :
    Private.reply p H P T m w = finish p H P T (accepted (hit p.b)
      (grindR (hit p.b) H (window (addr P.toList (root p H P T) m) (base w) (limit p)))) := by
  rw [reply_eq_scan_attempts p len]
  exact congrArg (fun tr ↦ finish p H P T (accepted (hit p.b) tr))
    (grindR_cutoff (hashes H P zeros T) hw (limit_le_attempts p) Vector.length_toList (base w))

end leanSphincs.QuantumGame.Stopped
