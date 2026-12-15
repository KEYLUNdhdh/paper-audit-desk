import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3030s2

def sum_expr (n : ℕ) : ℚ :=
  Finset.sum (Finset.Icc 1 n) (fun k : ℕ =>
    ((k : ℚ) * (Nat.choose n k : ℚ) ^ 2 * (Nat.choose (n + k) k : ℚ) ^ 2) *
    ((1 : ℚ) / (2 * (k : ℚ)) +
     Finset.sum (Finset.Icc 1 (n + k)) (fun i : ℕ => (1 : ℚ) / (i : ℚ)) +
     Finset.sum (Finset.Icc 1 (n - k)) (fun i : ℕ => (1 : ℚ) / (i : ℚ)) -
     2 * Finset.sum (Finset.Icc 1 k) (fun i : ℕ => (1 : ℚ) / (i : ℚ))))

def claim_1 : Prop :=
  sum_expr 1 = 0 ∧ sum_expr 2 = 0 ∧ sum_expr 3 = 0

end Audit.A3030s2
