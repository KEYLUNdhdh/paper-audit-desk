import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s3

def lapAt (V : Type) [Fintype V] (mult : V → V → ℕ) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (mult v w : ℤ) * (f v - f w)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (mult : V → V → ℕ),
    (∀ a b : V, mult a b = mult b a) →
    (∀ a : V, mult a a = 0) →
    (∀ a b : V, Relation.ReflTransGen (fun x y : V => mult x y ≠ 0) a b) →
    ∀ f : V → ℤ,
      (∃ a b : V, f a ≠ f b) →
      (∃ v : V, (∀ u : V, f u ≤ f v) ∧ 0 < lapAt V mult f v) ∧
      (∃ v : V, (∀ u : V, f v ≤ f u) ∧ lapAt V mult f v < 0)

end Audit.A3560s3
