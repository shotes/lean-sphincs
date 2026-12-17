module

public import Proof.Qrom.Assembly.EventWinTable
public import Proof.Qrom.Assembly.Ranked

@[expose] public section

/-! # The agreement hypothesis of `win_classes_agree` holds on runtime 1

`win_classes_agree` asks the digest oracle to hold the table value `v s` at the honest cell of every
retained position, the cell being computed from the key of the private game *at that oracle*. On
runtime 1 (`Graph.wired p P T v H`, the cells of the graph table `Tg p P T` hardwired to `v`) this
holds for every `H` and `v` (`agree_wired`): the typed key's parameter, chain and FORS secrets and
surrogates are read from SHAKE256 alone and are those of `Tg` (`parameter_keysOf`), so the honest
cell is the cell of `Tg`, filled with `v`.

Hence `win_classes_wired`: a win of the private game at runtime 1 has the four classes with no
hypothesis on the table, the digest oracle being `wired p P T v H` and the table values `v`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

/-- The typed SHAKE256 of the private game is the graph table's. -/
theorem shakeFn_eq_shakeOf (p : Profile) (P : Private.Word) (T : Private.Table) :
    shakeFn p P T = @shakeOf p.params P T := by
  funext x
  have key : ∀ (n : ℕ) (hn : n = 20480) (h : 8 * 20480 = 8 * n),
      (ofBytesLE 20480 (Private.expansion P Private.zeros T x 20480)).cast h =
        ofBytesLE n (Private.expansion P Private.zeros T x n) := by
    rintro n rfl h
    rfl
  exact key _ (shakeBytes_eq p) _

/-- **The parameter of the private key is the graph table's**, at every Keccak-256. -/
theorem parameter_keysOf (p : Profile) (f : QueryImpl HashSpec Id) (P : Private.Word)
    (T : Private.Table) :
    letI := p.params
    (keysOf p f (shakeFn p P T) Private.zeros).1.parameter =
      @parT p.params (@shakeOf p.params P T) (decSeed Private.zeros) := by
  let _ : Params := p.params
  rw [shakeFn_eq_shakeOf]
  exact keyParameter_shakePrefix _

/-- **The honest cells of the private key are the cells of `Tg`.** -/
theorem cell_keysOf (p : Profile) (f : QueryImpl HashSpec Id) (P : Private.Word) (T : Private.Table)
    (s : @Act p.params) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    cell pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
      (surrogates pk.parameter seed) s v = (Tg p P T).cell s v := by
  let _ : Params := p.params
  intro pk seed
  show cell pk.parameter _ _ _ s v = cell (parT (shakeOf P T) (decSeed Private.zeros))
    (otsT (shakeOf P T) (decSeed Private.zeros)) (ftsT (shakeOf P T) (decSeed Private.zeros))
    (surT (shakeOf P T) (decSeed Private.zeros)) s v
  have hP : pk.parameter = parT (shakeOf P T) (decSeed Private.zeros) := parameter_keysOf p f P T
  simp only [pk] at hP ⊢
  rw [hP, shakeFn_eq_shakeOf, otsSecrets_eq, ftsSecrets_eq]
  rfl

/-- **Runtime 1 agrees with the table** at the honest cells of the private key. -/
theorem agree_wired (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let f := keccakFn (wired p P T v H) R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    ∀ s : Act, wired p P T v H (cell pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) (surrogates pk.parameter seed) s v) = v s := by
  intro f pk seed s
  rw [cell_keysOf p f P T s v]
  exact (Tg p P T).agrees_fill v H s

/-- **The four classes of a win at runtime 1**, with no hypothesis on the table. -/
theorem win_classes_wired (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (v : @Act p.params → DigestResponse) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH (wired p P T v H)) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH (wired p P T v H)) P T R) o) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let G := wired p P T v H
    let f := keccakFn G R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let ots := otsSecrets f pk.parameter seed
    let fts := ftsSecrets f pk.parameter seed
    let sur := surrogates pk.parameter seed
    (∃ x ∈ trace f pk m σ, G (address x) ∈ structTgt pk.parameter ots fts sur v (address x)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (canonicalMessage f pk.parameter seed (index f pk m σ) lay)
        (trace f pk m σ)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (chosenWord f pk.parameter seed (index f pk m σ) lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk m σ) lay)
          (keyLeaf (index f pk m σ) lay) seed)
        (trace f pk m σ)) ∨
    FreshCanonical f pk seed (typedLog p f (shakeFn p P T) Private.zeros o.2) m σ :=
  win_classes_agree p (wired p P T v H) P T R o hlog hw v (agree_wired p H P T R v)

end leanSphincs.QuantumGame.Qrom.Assembly
