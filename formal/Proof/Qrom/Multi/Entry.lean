module

public import Proof.Qrom.Multi.Store
public import Proof.Qrom.Assembly.PrunedPlay

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

noncomputable def seqUnit {s : QuantumOracleSpec.{0, 0}} {B : QReg} :
    (n : ℕ) → (Fin n → QComp s B B Unit) → QComp s B B Unit
  | 0, _ => QuantumComp₂.pure ()
  | n+1, f => (f 0).bind fun _ ↦ seqUnit n fun i ↦ f i.succ

variable {n : ℕ} (p : Profile) (A : Fin n → Word) (w : @Worldₙ p.params n)

noncomputable def setupPrefix : QComp (@Machineₙ p.params n) U U Unit :=
  letI := p.params
  seqUnit n fun u ↦ liftR u (Staged.setup p (A u) (restrict w u))

noncomputable def entryAt : SubState (U × @Storeₙ p.params n) :=
  letI := p.params
  Cut.after (oracleₙ n) (setupPrefix p A w) ((SubState.basis ()).prod (oracleₙ n).init)

end leanSphincs.QuantumGame.Multi.Shared
