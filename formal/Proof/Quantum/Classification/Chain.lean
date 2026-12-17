module

public import Proof.Classification.Hidden

@[expose] public section

/-! The quantum-facing form of a WOTS+C chain exception: a forward match or a contact at some chain.

The classical `Wots.ChainException` keeps four branches (a forward match, two edges, two contacts, or
an encoding marker with a contact). Each of the last three contains a contact, so a chain exception is
a forward match or a contact. A contact may use the true hidden predecessor: it is a queried edge just
below a published position reaching its frontier, not a distinct-input collision
(`Contact.hidden_or_output` splits it). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Wots

variable [Params]
open Concrete Chain

variable {f : QueryImpl HashSpec Id} {parameter : PublicParameter} {lay : Layer}
  {tree : TreeIndex} {leaf : LeafIndex} {reference : Encoding} {secret : ChainIndex → Digest}

/-- The second edge of two consecutive edges below a published position is a contact. -/
theorem TwoEdge.contact {index : ChainIndex} {position : Digit} {frontierValue : Digest}
    {trace : List HashInput}
    (h : TwoEdge f parameter lay tree leaf index position frontierValue trace) :
    Contact f parameter lay tree leaf index position frontierValue trace := by
  obtain ⟨-, second, -, middle, -, hsecond, -, htrace, -, hvalue⟩ := h
  exact ⟨second, middle, hsecond, htrace, hvalue⟩

/-- A chain exception is a forward match or a contact at some chain. -/
theorem ChainException.forward_or_contact {trace : List HashInput}
    (h : ChainException f parameter lay tree leaf reference secret trace) :
    (∃ index, ForwardMatch f parameter lay tree leaf index (secret index) (reference index) trace) ∨
    ∃ index, Contact f parameter lay tree leaf index (reference index)
      (frontier f parameter lay tree leaf reference secret index) trace := by
  rcases h with hforward | ⟨index, htwo⟩ | ⟨left, -, -, hcontact, -⟩ | ⟨index, -, hcontact⟩
  · exact Or.inl hforward
  · exact Or.inr ⟨index, TwoEdge.contact htwo⟩
  · exact Or.inr ⟨left, hcontact⟩
  · exact Or.inr ⟨index, hcontact⟩

/-- A contact queries the hidden honest predecessor of its chain, or is a chain output match. -/
theorem Contact.hidden_or_output {trace : List HashInput} {index : ChainIndex}
    (h : Contact f parameter lay tree leaf index (reference index)
      (frontier f parameter lay tree leaf reference secret index) trace) :
    HiddenPredecessor f parameter lay tree leaf reference secret trace ∨
      ChainOutputMatch f parameter lay tree leaf secret trace :=
  contact_hidden_or_output f parameter lay tree leaf reference secret trace index h

end leanSphincs.Security.Wots
