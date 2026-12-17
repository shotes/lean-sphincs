module

public import Proof.Quantum.Games.Public
public import Proof.Quantum.InputCap.Agree

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.InputCap

theorem honest_agree {H G : Hashes Id} (p : Profile) (s : Seed) (h : ShakeLe H)
    (ha : AgreeShort H G) : honest p s H = honest p s G := by
  have hs : s.toList.length ≤ 32 := (Vector.length_toList ..).le
  let make := fun (K : Hashes Id) (k : Bytes × SecretKey) ↦
    Honest.mk k.1 (fun m ↦ (Gen.sign K k.2 m.toList).run)
      (fun f ↦ (Gen.verify K k.1 f.1.toList f.2).run)
  have hm (k : Bytes × SecretKey) (hk : Capped k.2) : make H k = make G k := by
    have hsign : (fun m : Req ↦ (Gen.sign H k.2 m.toList).run) =
        (fun m : Req ↦ (Gen.sign G k.2 m.toList).run) :=
      funext fun m ↦ congrArg Id.run (sign_eq ha h hk m.toList)
    have hver : (fun f : F ↦ (Gen.verify H k.1 f.1.toList f.2).run) =
        (fun f : F ↦ (Gen.verify G k.1 f.1.toList f.2).run) :=
      funext fun f ↦ congrArg Id.run (verify_eq ha k.1 f.1.toList f.2)
    unfold make
    rw [hsign, hver]
  exact (hm _ (keygen_capped h hs p.b)).trans
    (congrArg (fun k ↦ make G (Id.run k)) (keygen_eq ha h hs p.b))

theorem shakeLe_romHashes {D : Type} (enc : Bytes → D) (H : D → DigestResponse)
    (X : D → ExpansionResponse) : ShakeLe (romHashes enc H X) := by
  intro x l
  exact List.length_take_le _ _

/-- Agreement is required only on the byte strings actually encodable by the honest algorithms.
A padding code unused by the honest implementation is still queryable by the adversary. -/
theorem honest_rom_eq {D E : Type} (p : Profile) (s : Seed) (d : Bytes → D) (e : Bytes → E)
    {H : D → DigestResponse} {H' : E → DigestResponse}
    {X : D → ExpansionResponse} {X' : E → ExpansionResponse}
    (hh : ∀ m : Bytes, m.length ≤ 842 → H (d m) = H' (e m))
    (hx : ∀ m : Bytes, m.length ≤ 842 → X (d m) = X' (e m)) :
    honest p s (romHashes d H X) = honest p s (romHashes e H' X') := by
  apply honest_agree p s (shakeLe_romHashes d H X)
  constructor
  · intro m hm
    simp only [romHashes, hh m hm]
  · intro m l hm _
    simp only [romHashes, hx m (le_trans hm (by decide : shakeCap ≤ 842))]

end leanSphincs.QuantumGame
