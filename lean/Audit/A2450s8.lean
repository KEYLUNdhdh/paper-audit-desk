import Mathlib

set_option autoImplicit false

namespace Audit.A2450s8

def L (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 10 n + 1

def v (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    p * (if n.factorization p = 1 then 1 else n.factorization p + 1)

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    v n ≤ n ∧
    L (v n) ≤ L n

end Audit.A2450s8
