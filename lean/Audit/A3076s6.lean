import Mathlib

set_option autoImplicit false

namespace Audit.A3076s6

structure BHyper (V : Type) [Fintype V] [DecidableEq V] where
  edges : Set (Finset V)
  rel : Set (Finset V × Finset V)
  symm : ∀ p, p ∈ rel → (p.2, p.1) ∈ rel

def trivialHyper : BHyper (Fin 2) where
  edges := {Finset.univ}
  rel := ∅
  symm := fun p h => absurd h (Set.notMem_empty p)

def Reducible2 {V : Type} [Fintype V] [DecidableEq V] (M : BHyper V) : Prop :=
  Finset.univ ∈ M.edges ∧
  ∀ T ∈ M.edges, 2 < T.card →
    ∃ A1 A2, A1 ∈ M.edges ∧ A2 ∈ M.edges ∧ A1 ∪ A2 = T ∧
      max A1.card A2.card < T.card ∧ (A1, A2) ∈ M.rel

def BH : Type 1 :=
  Sigma fun V : Type => Sigma fun hF : Fintype V =>
    Sigma fun hD : DecidableEq V => @BHyper V hF hD

def trivialBH : BH :=
  ⟨Fin 2, inferInstance, inferInstance, trivialHyper⟩

def IsStep : BH → BH → Prop
  | ⟨V, hF, hD, M⟩, ⟨V', hF', hD', M'⟩ =>
    ∃ (L X : Finset V) (τ1 τ2 : V → V'),
      L ∈ M.edges ∧ X ⊆ L ∧ Function.Injective τ1 ∧
      Set.InjOn τ2 L ∧
      (∀ a b, b ∈ L → (τ1 a = τ2 b ↔ a = b ∧ a ∈ X)) ∧
      (∀ w, (∃ a, τ1 a = w) ∨ (∃ b ∈ L, τ2 b = w)) ∧
      (∀ w, w ∈ M'.edges ↔
        (∃ e ∈ M.edges, w = @Finset.image V V' hD' τ1 e) ∨
        (∃ e ∈ M.edges, e ⊆ L ∧ w = @Finset.image V V' hD' τ2 e) ∨
        (∃ K1 ∈ M.edges, ∃ K2 ∈ M.edges, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧
          w = @Finset.image V V' hD' τ1 K1 ∪
            @Finset.image V V' hD' τ2 K2)) ∧
      (∀ p, p ∈ M'.rel ↔
        (∃ q ∈ M.rel, p = (@Finset.image V V' hD' τ1 q.1,
          @Finset.image V V' hD' τ1 q.2)) ∨
        (∃ q ∈ M.rel, q.1 ⊆ L ∧ q.2 ⊆ L ∧
          p = (@Finset.image V V' hD' τ2 q.1,
            @Finset.image V V' hD' τ2 q.2)) ∨
        (∃ K1 ∈ M.edges, ∃ K2 ∈ M.edges, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧
          p = (@Finset.image V V' hD' τ1 K1,
            @Finset.image V V' hD' τ2 K2)))

inductive ReflBH : BH → Prop
  | trivial : ReflBH trivialBH
  | step {b b' : BH} (hb : ReflBH b) (hs : IsStep b b') : ReflBH b'

def IsReflectionComplex {V : Type} [Fintype V] [DecidableEq V]
    (M : BHyper V) : Prop :=
  ReflBH ⟨V, inferInstance, inferInstance, M⟩

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (M : BHyper V),
    IsReflectionComplex M → Reducible2 M

end Audit.A3076s6
