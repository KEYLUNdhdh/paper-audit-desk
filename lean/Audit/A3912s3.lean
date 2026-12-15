import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s3

def chi3Z (k : ℤ) : ℤ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

noncomputable def polyG (F : Type) [Field F] (q : ℕ) : Polynomial F :=
  1 + ∑ k ∈ Finset.Icc 2 (q - 2), Polynomial.C (((chi3Z (k : ℤ) + chi3Z (1 - (k : ℤ)) : ℤ) : F) / 3) * Polynomial.X ^ (k - 1) + Polynomial.C ((1 : F) / 3) * Polynomial.X ^ (q - 2) - Polynomial.C ((2 : F) / 3) * Polynomial.X ^ (q - 1)

def polyEquiv (F : Type) [Field F] (A B : Polynomial F) : Prop :=
  ∀ x : F, Polynomial.eval x A = Polynomial.eval x B

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F],
    Odd q → q % 3 = 2 →
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ p ^ r = q) →
    Fintype.card F = q →
    polyEquiv F ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ (q - 2)) (polyG F q)

end Audit.A3912s3
