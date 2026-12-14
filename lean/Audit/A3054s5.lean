import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s5

def HFree {α : Type} {β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∀ f : β → α, Function.Injective f → ¬ (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y))

def CompleteTo {α : Type} (G : SimpleGraph α) (A : Finset α) (B : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

def AnticompleteTo {α : Type} (G : SimpleGraph α) (A : Finset α) (B : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def claim_1 : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (H : SimpleGraph β),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
        HFree G H →
        ∃ A : Finset α, ∃ B : Finset α,
          Disjoint A B ∧
          (Fintype.card α : ℝ) ^ δ ≤ (A.card : ℝ) ∧
          (Fintype.card α : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          (CompleteTo G A B ∨ AnticompleteTo G A B)

end Audit.A3054s5
