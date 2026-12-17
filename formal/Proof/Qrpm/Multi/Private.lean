module

public import Proof.Qrpm.Multi.Prf

@[expose] public section

/-!
# The intermediate and the private multi-user games

* `originalWin`: one uniform permutation `σ`, independent uniform seeds `z i` with replacement,
  the honest vector `rpmHonest p (z i) σ`.
* `middleWin`: after the SHAKE hop, one independent permutation `π` and, for every user, an
  independent uniform key word `A i`, table `T i` and *private* PRF key `k i`
  (`avg_extracted`: the exposed rates of all users have exactly this product law).
* `privateWin`: after the PRF hop, private uniform bases `R i : Bases` replace the PRF; the
  public hash stays `publicH π`. The flag `Function.Injective A` is an outer factor: the event of
  colliding key words is paid separately, at `C(n, 2) / 2^160` (`avg_field_split`), and never
  conditioned on.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Qrpm (Permutation Rate Edge keyP keyK streams avg_material card_bytes)
open scoped ENNReal

variable {n P : ℕ}

/-- The public multi-user game at the original permutation, averaged permutation first. -/
noncomputable def originalWin (p : Profile) (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun z ↦ winOf (Parallel.oracle P (rpmAction σ)) (originalN p z σ) a

/-- After the SHAKE hop: tagged public words `A`, tables `T`, private PRF keys `k`. -/
noncomputable def middleWin (p : Profile) (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  avg fun A ↦ avg fun T ↦ avg fun k ↦ avg fun π ↦
    winOf (Parallel.oracle P (rpmAction π)) (middleN p A k T π) a

/-- **The private game.** Independent private material `(A i, T i, R i)` per user, one public
permutation, and the outer flag that the public key words are pairwise distinct. -/
noncomputable def privateWin (p : Profile) (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  avg fun A : Fin n → Word ↦ flag (Function.Injective A) * avg fun T ↦ avg fun R ↦ avg fun π ↦
    winOf (Parallel.oracle P (rpmAction π)) (detachedN p A T R π) a

/-- Probability of colliding public key words. -/
noncomputable def fieldBad (n : ℕ) : ℝ≥0∞ := n.choose 2 * (2^160)⁻¹

theorem rpmWin_eq_original (p : Profile) (a : Adversary n P Parallel.Rpm) :
    rpmWin p a = originalWin p a := by
  rw [rpmWin, sampledWin_uniform, avg_prod]
  exact avg_congr fun σ ↦ avg_congr fun z ↦
    congrArg (fun h ↦ winOf (Parallel.oracle P (rpmAction σ)) h a)
      (funext fun i ↦ schemeAt_eq p (z i) σ)

/-- The key material read from one user's rates is uniform and independent. -/
theorem avg_material_tuple (f : Word × Seed × Table → ℝ≥0∞) :
    avg (fun r : Edge → Rate ↦ f (keyP (r none), keyK (r none), streams r)) = avg f :=
  (avg_material fun w k T ↦ f (w, k, T)).trans
    ((avg_congr fun w ↦ (avg_prod fun c : Seed × Table ↦ f (w, c)).symm).trans (avg_prod f).symm)

/-- **Product law of the exposed rates.** All users' exposed rates have the law of independent
uniform key words, PRF keys and tables, for every payoff. -/
theorem avg_rates (F : (Fin n → Word) → (Fin n → Seed) → (Fin n → Table) → ℝ≥0∞) :
    avg (fun r : Fin n × Edge → Rate ↦ F (fun i ↦ keyP (r (i, none)))
      (fun i ↦ keyK (r (i, none))) (fun i ↦ streams (row r i))) =
      avg fun A ↦ avg fun T ↦ avg fun k ↦ F A k T := by
  let g (y : Edge → Rate) : Word × Seed × Table := (keyP (y none), keyK (y none), streams y)
  calc avg (fun r : Fin n × Edge → Rate ↦ F (fun i ↦ keyP (r (i, none)))
        (fun i ↦ keyK (r (i, none))) (fun i ↦ streams (row r i)))
      = avg fun y : Fin n → Edge → Rate ↦
          F (fun i ↦ (g (y i)).1) (fun i ↦ (g (y i)).2.1) (fun i ↦ (g (y i)).2.2) :=
        avg_curry fun y : Fin n → Edge → Rate ↦
          F (fun i ↦ (g (y i)).1) (fun i ↦ (g (y i)).2.1) (fun i ↦ (g (y i)).2.2)
    _ = avg fun x : Fin n → Word × Seed × Table ↦
          F (fun i ↦ (x i).1) (fun i ↦ (x i).2.1) (fun i ↦ (x i).2.2) :=
        avg_fun g avg_material_tuple fun x ↦
          F (fun i ↦ (x i).1) (fun i ↦ (x i).2.1) (fun i ↦ (x i).2.2)
    _ = avg fun A ↦ avg fun c : Fin n → Seed × Table ↦
          F A (fun i ↦ (c i).1) (fun i ↦ (c i).2) :=
        avg_pi_prod (α := fun _ ↦ Word) (β := fun _ ↦ Seed × Table)
          fun A c ↦ F A (fun i ↦ (c i).1) (fun i ↦ (c i).2)
    _ = _ := avg_congr fun A ↦
        (avg_pi_prod (α := fun _ ↦ Seed) (β := fun _ ↦ Table) (F A)).trans (avg_comm _)

theorem avg_extracted (p : Profile) (a : Adversary n P Parallel.Rpm) :
    (avg fun r ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (extractedN p r π) a) =
      middleWin p a :=
  avg_rates fun A k T ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (middleN p A k T π) a

theorem card_word : (Fintype.card Word : ℝ≥0∞) = 2 ^ 160 :=
  (card_bytes 20).trans (by norm_num)

/-- **Public-field split.** Colliding public key words are paid once; the payoff is kept on the
injective event as an outer factor. -/
theorem avg_field_split (X : (Fin n → Word) → ℝ≥0∞) (hX : ∀ A, X A ≤ 1) :
    avg X ≤ (avg fun A ↦ flag (Function.Injective A) * X A) + fieldBad n := by
  have point (A : Fin n → Word) :
      X A ≤ flag (Function.Injective A) * X A + flag (¬Function.Injective A) := by
    by_cases hA : Function.Injective A
    · rw [flag_true hA, one_mul]; exact le_self_add
    · rw [flag_true hA, flag_false hA, zero_mul, zero_add]; exact hX A
  refine (avg_mono point).trans ?_
  rw [avg_add]
  exact add_le_add le_rfl ((avg_not_injective_pairs n).trans_eq (by rw [card_word, fieldBad]))

end leanSphincs.QuantumGame.Multi.Qrpm
