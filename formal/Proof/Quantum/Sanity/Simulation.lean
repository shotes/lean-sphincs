module

public import Proof.Quantum.Sanity.Agrees
public import Proof.Quantum.Sanity.Counted
public import Proof.Signing.Costed

/-! # The adversary's phase of an embedded classical adversary

At a fixed permutation, `runAdversary` on `ofClassical hw adversary` runs as the counted run of
the classical adversary (`countedOracles`) with `π` and `π⁻¹` answered by `σ`: the same forgery,
the same signing transcript, and as many rounds as the classical run counts `direct`
(`agrees_go`). -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp OracleSpec Model.Quantum

variable {numUsers width : ℕ} {Seed PublicKey SecretKey Message Signature : Type}

/-- A transcript of the classical game as a signing log of the quantum game. -/
def toSigningLog (log : QueryLog (Model.SigningOracle numUsers Message Signature)) :
    SigningLog numUsers Message Signature :=
  log.map fun entry ↦ (entry.1, entry.2)

section go

variable (hw : 0 < width) (scheme : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
  (secretKeys : Fin numUsers → SecretKey)

/-- `simulateQ` of the embedding after a query. -/
theorem simulateQ_classicalImpl_query_bind {α : Type}
    (t : (Model.RandomPermutationOracles + Model.SigningOracle numUsers Message Signature).Domain)
    (k : (Model.RandomPermutationOracles + Model.SigningOracle numUsers Message Signature).Range t →
      OracleComp (Model.RandomPermutationOracles + Model.SigningOracle numUsers Message Signature) α) :
    simulateQ (classicalImpl (width := width) hw) (liftM (OracleSpec.query t) >>= k) =
      (classicalImpl hw t).bind fun u ↦ simulateQ (classicalImpl hw) (k u) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

/-- A coin of the embedded adversary is a coin of the run. -/
theorem go_coin (n : ℕ)
    (k : Fin (n + 1) → QComp (AdversaryOracles numUsers width Message Signature) UnitRegister
      UnitRegister (Fin numUsers × Message × Signature))
    (log : SigningLog numUsers Message Signature) (rounds : ℕ) :
    runAdversary.go scheme secretKeys ((classicalImpl hw (.inl (.inl n))).bind k) log rounds =
      (QComp.coinImpl (QuantumRandomPermutationOracles width) UnitRegister n).bind fun a ↦
        runAdversary.go scheme secretKeys (k a) log rounds :=
  rfl

/-- A call of `π` or `π⁻¹` of the embedded adversary is a basis round of the run, counted. -/
theorem go_perm (q : Model.PermutationQuery Model.KeccakState)
    (k : Model.KeccakState → QComp (AdversaryOracles numUsers width Message Signature) UnitRegister
      UnitRegister (Fin numUsers × Message × Signature))
    (log : SigningLog numUsers Message Signature) (rounds : ℕ) :
    runAdversary.go scheme secretKeys ((classicalImpl hw (.inl (.inr q))).bind k) log rounds =
      (QComp.callBasis (spec := QuantumRandomPermutationOracles width) (.inl ()) UnitRegister
        (queryInput q) (readAnswer hw)).bind fun a ↦
          runAdversary.go scheme secretKeys (k a) log (rounds + 1) :=
  rfl

/-- A signing request of the embedded adversary is signed by the classical signer and logged. -/
theorem go_sign (req : Fin numUsers × Message)
    (k : Option Signature → QComp (AdversaryOracles numUsers width Message Signature) UnitRegister
      UnitRegister (Fin numUsers × Message × Signature))
    (log : SigningLog numUsers Message Signature) (rounds : ℕ) :
    runAdversary.go scheme secretKeys ((classicalImpl hw (.inr req)).bind k) log rounds =
      (runClassical (width := width) (B := UnitRegister) (scheme.sign (secretKeys req.1) req.2)).bind
        fun answer ↦
        (QComp.act (B := QReg.of ((AdversaryOracles numUsers width Message Signature).In (Sum.inr req) ×
            UnitRegister)) (SubInstrument.relabel (Equiv.punitProd UnitRegister).symm)).bind fun _ ↦
          (QComp.act (A := QReg.of ((AdversaryOracles numUsers width Message Signature).Out (Sum.inr req) ×
            UnitRegister)) (SubInstrument.relabel (Equiv.punitProd UnitRegister))).bind fun _ ↦
            runAdversary.go scheme secretKeys (k answer) (log ++ [(req, answer)]) rounds :=
  rfl

end go

variable {σ : Equiv.Perm Model.KeccakState}

/-- The two relabellings around a signing request cancel. -/
theorem Agrees.relabel_cancel {α : Type} (req : Fin numUsers × Message)
    {x : QComp (QuantumRandomPermutationOracles width) UnitRegister UnitRegister α} {p : ProbComp α}
    (h : Agrees σ x p) :
    Agrees σ
      ((QComp.act (B := QReg.of ((AdversaryOracles numUsers width Message Signature).In (Sum.inr req) ×
            UnitRegister)) (SubInstrument.relabel (Equiv.punitProd UnitRegister).symm)).bind fun _ ↦
        (QComp.act (A := QReg.of ((AdversaryOracles numUsers width Message Signature).Out (Sum.inr req) ×
            UnitRegister)) (SubInstrument.relabel (Equiv.punitProd UnitRegister))).bind fun _ ↦ x) p := by
  rw [Agrees, QuantumRuntime.run₂_act_bind]
  simp only [QuantumRuntime.run₂_act_bind]
  change (((SubInstrument.relabel (Equiv.punitProd Unit).symm :
      SubInstrument Unit (PUnit.{1} × Unit) Unit).frame (permutationRuntime width σ).D).bind fun _ ↦
        ((SubInstrument.relabel (Equiv.punitProd Unit) :
          SubInstrument (PUnit.{1} × Unit) Unit Unit).frame (permutationRuntime width σ).D).bind
      fun _ ↦ (permutationRuntime width σ).run₂ .instruments x) = _
  rw [← SubInstrument.bind_assoc, SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
  have hrefl : ((Equiv.punitProd Unit).symm.prodCongr
      (Equiv.refl (permutationRuntime width σ).D)).trans
        ((Equiv.punitProd Unit).prodCongr (Equiv.refl (permutationRuntime width σ).D)) =
      Equiv.refl _ := by
    ext ⟨a, d⟩
    rfl
  rw [hrefl, SubInstrument.relabel_refl, SubInstrument.pure_bind]
  exact h

/-- **The adversary's phase at a fixed permutation.** The run of the embedded adversary from
the log `L` and the round count `r` agrees with the counted classical run from the empty
transcript and zero counts, its transcript appended to `L` and its count `direct` added to `r`. -/
theorem agrees_go (hw : 0 < width)
    (scheme : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (oa : OracleComp (Model.RandomPermutationOracles + Model.SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature))
    (L : SigningLog numUsers Message Signature) (r : ℕ) :
    Agrees σ (runAdversary.go scheme secretKeys (simulateQ (classicalImpl hw) oa) L r)
      (simulateQ (Model.permutationImpl σ)
        ((fun z ↦ (z.1, L ++ toSigningLog z.2.1, r + z.2.2 .direct)) <$>
          (simulateQ (Model.countedOracles scheme secretKeys) oa).run ([], 0))) := by
  induction oa using OracleComp.inductionOn generalizing L r with
  | pure a =>
    have hR : simulateQ (Model.permutationImpl σ)
        ((fun z ↦ (z.1, L ++ toSigningLog z.2.1, r + z.2.2 .direct)) <$>
          (simulateQ (Model.countedOracles scheme secretKeys)
            (pure a : OracleComp (Model.RandomPermutationOracles +
              Model.SigningOracle numUsers Message Signature) _)).run ([], 0)) =
        pure (a, L, r) := by
      simp [toSigningLog]
    rw [hR]
    exact Agrees.pure (a, L, r)
  | query_bind t k ih =>
    rw [simulateQ_classicalImpl_query_bind]
    rcases t with (n | q) | req
    · rw [go_coin, Transfer.usersRun_query_bind_inl, map_bind, simulateQ_bind]
      have hc : (0 : Model.QueryCounts) +
          Model.QueryCounts.single .direct (Model.permutationCallCost (.inl n)) = 0 := by
        simp [Model.QueryCounts.single, Model.permutationCallCost]
      simp only [hc]
      erw [simulateQ_spec_query]
      exact (agrees_coin n).bind fun u ↦ ih u L r
    · rw [go_perm, Transfer.usersRun_query_bind_inl, map_bind, simulateQ_bind]
      erw [simulateQ_spec_query, permutationImpl_inr, pure_bind]
      refine Agrees.bind_pure (agrees_callBasis hw q) ?_
      rw [run_countedOracles_shift, Functor.map_map]
      refine (ih _ L (r + 1)).congr_right ?_
      congr 2
      funext z
      simp [Model.QueryCounts.single, Model.permutationCallCost, add_assoc, add_comm 1]
    · rw [go_sign, Transfer.usersRun_query_bind_inr, map_bind]
      have hG : ∀ res : Option Signature × ℕ,
          (fun z ↦ (z.1, L ++ toSigningLog z.2.1, r + z.2.2 .direct)) <$>
            (simulateQ (Model.countedOracles scheme secretKeys) (k res.1)).run
              ([] ++ [⟨req, res.1⟩], 0 + Model.QueryCounts.single .sign 1 +
                Model.QueryCounts.single .signer res.2) =
          (fun z ↦ (z.1, (L ++ [(req, res.1)]) ++ toSigningLog z.2.1, r + z.2.2 .direct)) <$>
            (simulateQ (Model.countedOracles scheme secretKeys) (k res.1)).run ([], 0) := by
        intro res
        rw [run_countedOracles_shift, Functor.map_map]
        congr 1
        funext z
        simp [toSigningLog, Model.QueryCounts.single]
      simp only [hG]
      refine ((agrees_runClassical (scheme.sign (secretKeys req.1) req.2)).bind
        fun a ↦ Agrees.relabel_cancel req (ih a (L ++ [(req, a)]) r)).congr_right ?_
      have e1 : simulateQ (Model.permutationImpl σ) (scheme.sign (secretKeys req.1) req.2) =
          Prod.fst <$> simulateQ (Model.permutationImpl σ)
            (Model.withQueryCost Model.permutationCallCost (scheme.sign (secretKeys req.1) req.2)) := by
        rw [← simulateQ_map, Signing.fst_map_withQueryCost]
      rw [e1, bind_map_left, simulateQ_bind]

end leanSphincs.QuantumSanity
