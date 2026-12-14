import Scheme.Spec

/-!
# Where the parts of a signature are

A signature is the randomizer, the `K` FORS openings (a secret and `A` siblings each), and for each of the three
layers a one-time signature (a counter and `V` chain values) and the siblings of its tree.
-/

namespace Support

open leanSphincs.Spec

/-- Where the hypertree part starts: after the randomizer and the FORS openings. -/
def forsEnd : Nat := N + K * (A + 1) * N

/-- The bytes of a one-time signature: the counter and the chain values. -/
def wotsBytes : Nat := 4 + V * N

/-- Where the signature of a layer starts; `layerStart 3` is the end of the signature. -/
def layerStart (layer : Nat) : Nat := forsEnd + ((LAYERS.take layer).map fun h => wotsBytes + h * N).sum

/-- The field of a signature that a byte belongs to. -/
def fieldOf (position : Nat) : String :=
  if position < N then "the randomizer"
  else if position < forsEnd then
    if (position - N) % ((A + 1) * N) < N then "a FORS secret" else "a FORS sibling"
  else
    let layer := if position < layerStart 1 then 0 else if position < layerStart 2 then 1 else 2
    let within := position - layerStart layer
    if within < 4 then s!"the counter of layer {layer}"
    else if within < wotsBytes then s!"a chain value of layer {layer}"
    else s!"a sibling of layer {layer}"

/-- The parts of a signature, named. -/
def partsOf (sig : List UInt8) : List (String × List UInt8) :=
  [("the randomizer", sig.take N), ("the FORS openings", (sig.drop N).take (forsEnd - N))] ++
    (List.range 3).flatMap fun layer =>
      let part := (sig.drop (layerStart layer)).take (layerStart (layer + 1) - layerStart layer)
      [(s!"the one-time signature of layer {layer}", part.take wotsBytes),
       (s!"the siblings of layer {layer}", part.drop wotsBytes)]

end Support
