import Mathlib

set_option autoImplicit false

namespace Audit.A3348s57

def claim_1 : Prop :=
  ∀ (p q k c : ℕ), Nat.Prime p → p < q → c ≥ 3 → k ≤ (q - c) / 2 →
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ k →
      (Nat.choose (k + c - 2 - (j - 1)) (c - 2) * Nat.choose (q / p - 1) ((j - 1) / p)) *
      (Nat.choose (k + c - 2 - (j + 1)) (c - 2) * Nat.choose (q / p - 1) ((j + 1) / p)) ≤
      (Nat.choose (k + c - 2 - j) (c - 2) * Nat.choose (q / p - 1) (j / p)) ^ 2

end Audit.A3348s57
