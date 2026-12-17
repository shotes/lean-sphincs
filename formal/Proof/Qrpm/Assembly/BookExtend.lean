module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.BookExtendStep

@[expose] public section

/-!
# The book state through one projected call

`State.extend`: the book state `State π p P T y f t bs L` is carried through one projected call
`Trial.t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)` to the page extended by the
call `(s, (z₁, z₂, x₀))`, given the compressed `k` cell at `s.1` fresh (`Fresh false s.1`, in
particular not hardwired) and the intermediate rate and capacity off both the trial registry
`reg π p P T y t` and the page registry `Trial.pageReg π L`. `State.extend_append`: the same with
the call appended. `State.none_zero`: on a book state, every branch of any call with an empty
answer is zero.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {A : QReg}

/-- **The book state through one projected call**, its call added to the page. -/
theorem State.extend {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ)
    (m₀ : Finset (@Joint.Coord p.params) × M) (s : X × Z) (u : X × Z → M → Option X → M)
    (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset (@Joint.Coord p.params) × M)
    (hf : Supp {a : Store p M | Live.Fresh false s.1 a} ρ.matrix)
    (hx : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (reg π p P T y t).2.2)
    (hc : Trial.cq π s (z₁, z₂, x₀) ∉ (reg π p P T y t).1)
    (hxL : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (Trial.pageReg π L).2.2)
    (hcL : Trial.cq π s (z₁, z₂, x₀) ∉ (Trial.pageReg π L).1) :
    State π p P T y f t bs ((s, (z₁, z₂, x₀)) :: L)
      (Trial.t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)) where
  safe := Trial.supp_t₃_hw m₀ π (fun a b e hb ↦ by
    change Deploy.SafeW π p P T y f bs a.2.1; rw [e]; exact hb) true s u h.safe _ _ _
  total := Trial.dsupp_t₃_noBot m₀ π true s u h.total _ _ _
  fixed := Trial.inv3_t₃ m₀ π s u h.fixed _ _ _ hx hc
  reads := Trial.dsupp_t₃_page_cons m₀ π L s u z₁ z₂ x₀ m₁ m₂ m₃ h.reads hf hxL hcL

theorem State.mono_pages {bs : List (@Batch p.params)} {L L' : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ) (hL : ∀ c ∈ L', c ∈ L) :
    State π p P T y f t bs L' ρ :=
  ⟨h.safe, h.total, h.fixed, h.reads.mono (Trial.pageD_mono π hL)⟩

/-- **The book state through one projected call**, its call appended to the page. -/
theorem State.extend_append {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ)
    (m₀ : Finset (@Joint.Coord p.params) × M) (s : X × Z) (u : X × Z → M → Option X → M)
    (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset (@Joint.Coord p.params) × M)
    (hf : Supp {a : Store p M | Live.Fresh false s.1 a} ρ.matrix)
    (hx : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (reg π p P T y t).2.2)
    (hc : Trial.cq π s (z₁, z₂, x₀) ∉ (reg π p P T y t).1)
    (hxL : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (Trial.pageReg π L).2.2)
    (hcL : Trial.cq π s (z₁, z₂, x₀) ∉ (Trial.pageReg π L).1) :
    State π p P T y f t bs (L ++ [(s, (z₁, z₂, x₀))])
      (Trial.t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)) :=
  (h.extend m₀ s u z₁ z₂ x₀ m₁ m₂ m₃ hf hx hc hxL hcL).mono_pages fun c hc ↦ by
    rcases List.mem_append.1 hc with hc | hc
    · exact List.mem_cons_of_mem _ hc
    · rw [List.mem_singleton.1 hc]; exact List.mem_cons_self

/-- **On a book state, every branch of a call with an empty answer is zero** (any `pr`). -/
theorem State.none_zero {bs : List (@Batch p.params)} {L : List Trial.Call}
    {ρ : SubState (A × Store p M)} (h : State π p P T y f t bs L ρ)
    (m₀ : Finset (@Joint.Coord p.params) × M) (pr : Bool) (s : X × Z)
    (u : X × Z → M → Option X → M) (r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M))
    (r₃ : Option X × (Finset (@Joint.Coord p.params) × M))
    (hn : r₁.1 = none ∨ r₂.1 = none ∨ r₃.1 = none) :
    (Trial.t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix = 0 :=
  Trial.t₃_none_zero_noBot m₀ π pr s u h.total r₁ r₂ r₃ hn

end leanSphincs.QuantumGame.Qrpm.Book

end
