module

public import Proof.Quantum.Stopped.Persistence
public import Proof.Quantum.Stopped.Stream
public import Proof.Quantum.Stopped.Bytes
public import Proof.Quantum.Stopped.View
public import Proof.Spec.Main

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open Spec Concrete Private leanSphincs.Quantum leanSphincs.Security _root_.Quantum
open scoped ENNReal

/-- Match the spec's byte hit test on every output, not only the accepted outputs. -/
theorem hit_par [Par] (o : HashOutput) : hit Par.b (bytesLE 32 o) = landedHit o := by
  let _ := Rpm.idHash (fun _ ↦ o)
  let _ := Rpm.idShake (fun _ ↦ 0)
  have he : Windows.digestIndex (bytesLE 32 o) = (blockIndex o).val := by
    have h4 := sign_digestInt o 22 4 (by omega)
    have hb : digestInt (truncateMessageDigest fun _ : DigestCall ↦ o) 26 1 =
        ((bytesLE 32 o).getD 26 0).toNat := by
      erw [sign_toNat_getD_bytesLE 32 o 26 (by omega), ← sign_digestByte o 26 (by omega), digestInt]
      simp
    have hi : digestIndex (truncateMessageDigest fun _ : DigestCall ↦ o) = blockIndex o :=
      digestIndex_truncate _
    rw [← hi]
    show _ = digestTree _ * 2 ^ bottomHeight + digestKeypair _
    rw [digestTree, digestKeypair, sign_forsMessageBytes, sign_treeIndexBytes, sign_leafIndexBytes,
      sign_bottomHeight, h4, hb]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [hit, landedHit, decide_eq_true_eq, Windows.Lands, he]
  exact sign_landed_iff _

theorem hit_output (p : Profile) : letI := p.params
    ∀ o : HashOutput, hit p.b (bytesLE 32 o) = landedHit o := by
  cases p
  · exact @hit_par (Profile.par .standard)
  · exact @hit_par (Profile.par .automated)

namespace Digest

/-- The fiber of public digest addresses for a fixed public pair. The projection back
into the public table is injective, including across messages. -/
abbrev Cell := Req × Base

variable (p : Profile) (H : Hash) (P : Word) (T : Table)

def wire (d : Cell) : Bytes := addr P.toList (root p H P T) d.1 d.2

theorem wire_injective : Function.Injective (wire p H P T) :=
  fun _ _ h ↦ Prod.ext (addr_inj h).1 (addr_inj h).2

abbrev View (p : Profile) := @ForsPrice.View p.params

variable {Y : Type} (proj : Y → HashOutput)

def pair (z : Cell × Y) : Bytes × Bytes := (wire p H P T z.1, bytesLE 32 (proj z.2))

def engine : Engine Cell Y (View p) :=
  letI := p.params
  { profile := p, addr := Prod.mk, hit := landedHit ∘ proj,
    view := Quantum.Fibers.outputKept ∘ proj,
    finish := fun _ _ o ↦ finish p H P T (o.map (pair p H P T proj)) }

theorem separate : (engine p H P T proj).Separate := fun _ _ _ _ h ↦ (Prod.mk.inj h).1

theorem injective (m : Req) : Function.Injective ((engine p H P T proj).addr m) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

variable (f : Cell → Y) (hf : ∀ d, bytesLE 32 (proj (f d)) = H (wire p H P T d))

include hf in
theorem full_trace (ds : List Cell) :
    (grindR (engine p H P T proj).hit f ds).map (pair p H P T proj) =
      grindR (hit p.b) H (ds.map (wire p H P T)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : hit p.b (H (wire p H P T d)) = (engine p H P T proj).hit (f d) := by
      rw [← hf, hit_output p]; rfl
    simp only [List.map_cons, grindR, h]
    rw [show pair p H P T proj (d, f d) = (wire p H P T d, H (wire p H P T d)) from
      Prod.ext rfl (hf d)]
    split
    · rfl
    · rw [ih]

theorem selected (tr : List (Cell × Y)) :
    accepted (hit p.b) (tr.map (pair p H P T proj)) =
      (accepted (engine p H P T proj).hit tr).map (pair p H P T proj) := by
  induction tr with
  | nil => rfl
  | cons z tr ih =>
    have h : hit p.b (pair p H P T proj z).2 = (engine p H P T proj).hit z.2 := hit_output p _
    simp only [List.map_cons, accepted, h, ih]; split <;> rfl

include hf in
theorem scanned (len : ∀ x, (H x).length = 32)
    (hw : Windows.WindowHit (hashes H P zeros T) P.toList (root p H P T) p.b (limit p))
    (m : Req) (w : Word) : Private.reply p H P T m w =
    ((engine p H P T proj).scan m (base w) f).answer := by
  let ds := (engine p H P T proj).cells m (base w)
  have hw' : ds.map (wire p H P T) = window (addr P.toList (root p H P T) m) (base w) (limit p) := by
    simp only [ds, Engine.cells, window, List.map_map]; rfl
  rw [reply_eq_scan p len P T hw, ← hw', ← full_trace p H P T proj f hf, selected]
  rfl

def read (d : Cell) : HashOutput := ofBytesLE 32 (H (wire p H P T d))

/-- Runtime 1 at a fixed public primitive. The same formula applies to the two public
oracles and their coherent variants. Only the static cutoff hypothesis is needed. -/
theorem detached {I : Type} {Rg : I → QReg} (len : ∀ x, (H x).length = 32)
    (hw : Windows.WindowHit (hashes H P zeros T) P.toList (root p H P T) p.b (limit p))
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) :
    avg (fun R ↦ winOf O (Private.detached p H P T R) a) =
      let h := Private.detached p H P T (fun _ ↦ Vector.replicate 20 0)
      ∑' o, flag (h.verify o.1 = true ∧ fresh o) * memoWeight O h.pk a o *
        (engine p H P T id).check (start (read p H P T)) o.2 :=
  (engine p H P T id).detached_eq p len P T O a _ base
    (scanned p H P T id _ (fun _ ↦ bytesLE_ofBytesLE (len _)) len hw)

/-- Runtime 2 on fresh values. Applies to both 256-bit digests and 1088-bit rate
outputs. This law does not assert that recorded permutation cells are fresh. -/
theorem price [Fintype Y] [Nonempty Y] {c : ℕ} (hb : Balanced proj c) {W : Type}
    (a : Policy Cell Y (View p) W) (w : W) (n : ℕ) (hn : n ≤ p.limit) :
    (engine p H P T proj).run a (fun s _ ↦ @ForsPrice.price p.params s.seen) n (start f) w ≤
      @Expectation.streamPrice p.params p.limit := by
  let _ := p.params
  exact ((engine p H P T proj).stopped_price (injective p H P T proj)
    (fibers_landedHit_comp proj hb) a n f w).trans (Expectation.streamPrice_mono hn)

end Digest
end leanSphincs.QuantumGame.Stopped
