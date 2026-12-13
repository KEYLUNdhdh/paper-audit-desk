import Mathlib

set_option autoImplicit false

namespace Audit.A2883s2

def fallingFactorial (n : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => n * fallingFactorial n k

def paperBinomial (n k : ℤ) : ℚ :=
  if 0 ≤ k then
    (fallingFactorial n k.toNat : ℚ) / (Nat.factorial k.toNat : ℚ)
  else
    0

def claim_1 : Prop :=
  ∀ n k : ℤ,
    paperBinomial n k =
      paperBinomial (n - 1) k + paperBinomial (n - 1) (k - 1)

end Audit.A2883s2
