import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s28

def claim_1 : Prop :=
  let p : ℕ := 3
  let s : ℕ := 2
  let q : ℕ := p ^ s
  let m : ℕ := 2
  let r : ℕ := q ^ m
  let N : ℕ := q - 1
  let n : ℕ := (r - 1) / N
  q = 9 ∧ N = 8 ∧ r = 81 ∧ n = 10 ∧
  Nat.gcd ((r - 1) / (q - 1)) N = 2 ∧
  n = 10 ∧ m = 2 ∧
  (1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40 =
    (1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40 ∧
  ((1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40).support = {0, 8, 10} ∧
  ((1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40).coeff 0 = 1 ∧
  ((1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40).coeff 8 = 40 ∧
  ((1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40).coeff 10 = 40 ∧
  (∀ w : ℕ, 0 < w → w ≤ n → w ≠ 8 → w ≠ 10 →
    ((1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40).coeff w = 0) ∧
  (1 : Polynomial ℤ) + Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40 =
    Polynomial.X ^ 8 * 40 + Polynomial.X ^ 10 * 40 + 1

end Audit.A3443s28
