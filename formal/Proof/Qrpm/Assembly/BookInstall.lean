module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# The book state through the deterministic tail

`State.install`: on a prepared world, with the page registry off the full frozen register, the book
state is carried through the tail `Trial.contR` of the signer to the issued batch pushed
(`DeployTrial.push`). `State.batches`: the book state depends on the installed batches only through
their membership.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial _root_.Quantum.Xmss.Assembly
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {A : QReg}

/-- **The book state depends on the batches only through their membership.** -/
theorem State.batches {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ) {bs' : List (@Batch p.params)}
    (he : ∀ g, g ∈ bs ↔ g ∈ bs') : State π p P T y f t bs' L ρ :=
  ⟨QuerySupportedOn.mono h.safe fun _ hs ↦ ⟨hs.1, fun g hg ↦ hs.2.1 g ((he g).2 hg),
      fun r hr ↦ let ⟨g, hg, hr'⟩ := hs.2.2 r hr; ⟨g, (he g).1 hg, hr'⟩⟩,
    h.total, h.fixed, h.reads⟩

/-- **The book state through the tail of the signer**, the issued batch pushed. -/
theorem State.install {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ)
    (hp : Prepared π p P T y f t)
    (hoff : OffW (Trial.pageReg π L) (Deploy.full π p P T y f)) (us : Req → Mark M) (m₀ : M)
    (m : Req) (tr : List (Base × HashOutput)) (r : Resp) :
    State π p P T y f t (DeployTrial.push π p P T y f t bs tr) L
      (((oracle p m₀).run₂ .instruments
        (realizeT (world p T y f) (Trial.contR π p P T us m (A := A) tr))).post ρ r) := by
  let _ := p.params
  have hreg : OffW (reg π p P T y t) (Deploy.full π p P T y f) :=
    offW_frozen π p P T y f t.1 t.2.1 t.2.2 hp.ok.1 hp.sep
  exact ⟨contR_safe π p P T y f us m₀ m t hp.cap tr ρ h.fixed h.safe r,
    contR_noBot π p P T y f us m₀ m tr ρ h.total r,
    contR_inv3 π p P T y f us m₀ m t hp.cap hreg tr ρ h.fixed h.safe r,
    contR_dsupp_db π p P T y f us m₀ m hp.cap hoff (Trial.on_pageEv π L) tr ρ h.reads r⟩

end leanSphincs.QuantumGame.Qrpm.Book

end
