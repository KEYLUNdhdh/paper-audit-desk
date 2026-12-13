import Mathlib

set_option autoImplicit false

namespace Audit.A3054s3

def IsHFree {α β : Type} [Fintype α] [Fintype β] (H : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  ¬ ∃ f : α → β, Function.Injective f ∧ ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b)

def HasEHProperty {α : Type} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {β : Type} [Fintype β] (G : SimpleGraph β), IsHFree H G →
    (∃ S : Finset β, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) ∧
      (Fintype.card β : ℝ) ^ δ ≤ (S.card : ℝ)) ∨
    (∃ S : Finset β, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) ∧
      (Fintype.card β : ℝ) ^ δ ≤ (S.card : ℝ))

def ObtainedBySubstitution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (H₁ : SimpleGraph α) (H₂ : SimpleGraph β) (H : SimpleGraph γ) : Prop :=
  2 ≤ Fintype.card α ∧ 2 ≤ Fintype.card β ∧
    ∃ v : α, ∃ e : γ ≃ {x : α ⊕ β // x ≠ Sum.inl v},
      ∀ x y, H.Adj (e.symm x) (e.symm y) ↔
        match x.1, y.1 with
        | Sum.inl u, Sum.inl u' => H₁.Adj u u'
        | Sum.inl u, Sum.inr _ => H₁.Adj u v
        | Sum.inr _, Sum.inl u' => H₁.Adj v u'
        | Sum.inr w, Sum.inr w' => H₂.Adj w w'

def claim_1 : Prop :=
  ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (H₁ : SimpleGraph α) (H₂ : SimpleGraph β) (H : SimpleGraph γ),
    HasEHProperty H₁ → HasEHProperty H₂ → ObtainedBySubstitution H₁ H₂ H →
    HasEHProperty H

end Audit.A3054s3
