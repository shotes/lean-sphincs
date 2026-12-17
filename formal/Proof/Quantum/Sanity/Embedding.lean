module

public import Proof.Quantum.Sanity.BasisCall
public import Model.Quantum.SufCma
public import Model.SufCma

/-! # A classical adversary as a quantum adversary

A classical adversary of `Model/SufCma.lean` runs as an adversary of `Model/Quantum/SufCma.lean`
that makes no superposition query: each call `π x` or `π⁻¹ y` is one round of the superposition
port with every slot in the basis state of that query and a zero answer register, measured in the
computational basis (`QComp.callBasis`); each signing request is passed on; each coin is a
uniform coin of the quantum program. -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp Model.Quantum

variable {numUsers width : ℕ} {PublicKey Message Signature : Type}

/-- The all-zero Keccak state, the answer register of a basis query. -/
def zeroState : Model.KeccakState := Vector.replicate 25 0

/-- The slot of a classical permutation query: its direction, its input and a zero answer
register. -/
def querySlot : Model.PermutationQuery Model.KeccakState → Slot
  | .forward x => (false, x, zeroState)
  | .inverse y => (true, y, zeroState)

/-- The input of a basis round for a classical permutation query: every slot holds the query. -/
def queryInput (q : Model.PermutationQuery Model.KeccakState) : PortReg width :=
  fun _ ↦ querySlot q

/-- The read-out of a basis round: the answer register of the first slot. -/
def readAnswer (hw : 0 < width) :
    (QuantumRandomPermutationOracles width).Out (.inl ()) →
      (QuantumRandomPermutationOracles width).Result (.inl ()) → Model.KeccakState :=
  fun o _ ↦ ((o : Fin width → Slot) ⟨0, hw⟩).2.2

/-- The adversary's oracles. -/
abbrev AdversaryOracles (numUsers width : ℕ) (Message Signature : Type) :=
  QuantumPermutationOracles width + SigningOracle numUsers Message Signature

/-- A classical signing request, passed on to the signing port. -/
noncomputable def signCall (req : Fin numUsers × Message) :
    QComp (AdversaryOracles numUsers width Message Signature) UnitRegister UnitRegister
      (Option Signature) :=
  (QuantumComp₂.query (L := LocalSig.instruments)
      (spec := AdversaryOracles numUsers width Message Signature)
      (Sum.inr req) UnitRegister (Equiv.punitProd UnitRegister).symm).bind fun answer ↦
    (QComp.act (SubInstrument.relabel (Equiv.punitProd UnitRegister))).bind fun _ ↦
      QuantumComp₂.pure answer

/-- The oracles of a classical adversary answered inside a quantum adversary: a coin by a
uniform coin, a call of `π` or `π⁻¹` by a basis round of the superposition port, and a signing
request by the signing port. -/
noncomputable def classicalImpl (hw : 0 < width) :
    QueryImpl (Model.RandomPermutationOracles + Model.SigningOracle numUsers Message Signature)
      (QComp (AdversaryOracles numUsers width Message Signature) UnitRegister UnitRegister)
  | .inl (.inl n) => QComp.coinImpl _ _ n
  | .inl (.inr q) =>
      QComp.callBasis (spec := AdversaryOracles numUsers width Message Signature) (.inl ())
        UnitRegister (queryInput q) (readAnswer hw)
  | .inr req => signCall req

/-- **A classical adversary as a quantum adversary** of width `width ≥ 1`. -/
noncomputable def ofClassical (hw : 0 < width)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Adversary numUsers width PublicKey Message Signature :=
  fun publicKeys ↦ simulateQ (classicalImpl hw) (adversary publicKeys)

end leanSphincs.QuantumSanity
