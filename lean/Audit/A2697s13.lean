import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s13

def basisVec (n : ℕ) : Fin 10 → ℤ :=
  fun j => if j.val = n then 1 else 0

def claim_1 : Prop :=
  ∃ B : (Fin 10 → ℤ) → (Fin 10 → ℤ) → (Fin 10 → ℤ),
    (∀ x y z : Fin 10 → ℤ, B (x + y) z = B x z + B y z) ∧
    (∀ x y z : Fin 10 → ℤ, B x (y + z) = B x y + B x z) ∧
    (∀ (c : ℤ) (x y : Fin 10 → ℤ), B (c • x) y = c • B x y) ∧
    (∀ (c : ℤ) (x y : Fin 10 → ℤ), B x (c • y) = c • B x y) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 8 →
      B (basisVec 0) (basisVec i) = basisVec (i + 1)) ∧
    (∀ i j : ℕ, i < 10 → j < 10 → j < i →
      B (basisVec i) (basisVec j) = 0)

end Audit.A2697s13
