import Mathlib

set_option autoImplicit false

namespace Audit.A3306s82

def DeltaC (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (x + 1) * (2 * x + 1) * DeltaC (x + 1) k - x ^ 2 * DeltaC x k
def tCF : ℕ → ℕ → ℚ
  | 0 => fun k => if k = 0 then 1 else 0
  | 1 => fun k => if k = 1 then 1 else 0
  | n + 2 => fun k => (if 2 ≤ k then tCF n (k - 2) else 0) - ((n : ℚ) ^ 2 / 4) * tCF n k
def claim_1 : Prop :=
  ∀ (x : ℂ) (n : ℕ),
    ∑ j ∈ Finset.range (n + 1), (-4 : ℂ) ^ (n - j) * (tCF (2 * n + 1) (2 * j + 1) : ℂ) * DeltaC x j
      = ∏ i ∈ Finset.range (2 * n), (x + ((i : ℂ) + 1))

end Audit.A3306s82
