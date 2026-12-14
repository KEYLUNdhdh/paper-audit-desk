import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s4

def L (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 10 n + 1

def v (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    p * (if n.factorization p = 1 then 1 else n.factorization p + 1)

def claim_1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    L (m * n) =
      L m + L n -
        (if m * n < 10 ^ (L m + L n - 1) then 1 else 0) ∧
    L m + L n - 1 ≤ L (m * n) ∧
    L (m * n) ≤ L m + L n

end Audit.A3538s4
