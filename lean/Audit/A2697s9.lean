import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s9

def lam {B : Type} [AddCommGroup B] [Group B] (g h : B) : B := g * h - g

def claim_1 : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Group B],
    (∀ a b c : B, a * (b + c) + a = a * b + a * c) →
    ∀ a b c : B,
      lam (a * b) c = lam a (lam b c) ∧
      a + lam a b = a * b ∧
      (a + lam a b, lam a ∘ lam b) = (a * b, lam (a * b)) ∧
      ∀ g h : B,
        (g + lam g h, lam g ∘ lam h) = (g * h, lam (g * h))

end Audit.A2697s9
