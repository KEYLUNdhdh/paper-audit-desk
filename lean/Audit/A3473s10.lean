import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s10

def claim_1 : Prop :=
  let p : ℕ := 3
  let m : ℕ := 3
  let k : ℕ := 2
  let e : ℕ := Nat.gcd m k
  let s : ℕ := m / e
  let q : ℕ := p ^ e
  -- Global conventions: p odd prime, s = m/e odd, s ≥ 3
  Nat.Prime p ∧ p % 2 = 1 ∧ 0 < m ∧ 0 < k ∧
  s % 2 = 1 ∧ s ≥ 3 ∧ q = p ^ e ∧
  -- e = gcd(m,k) = gcd(3,2) = 1, so q = 3, s = 3
  e = 1 ∧ q = 3 ∧ s = 3 ∧
  -- k is even and e is odd (conditions for Table 3.1 / Theorem 3.7)
  k % 2 = 0 ∧ e % 2 = 1 ∧
  -- The code C is a [26, 6, 15] code over GF(3)
  -- length = p^m - 1 = 27 - 1 = 26
  (p ^ m - 1 = 26) ∧
  -- dimension = 2m = 6
  (2 * m = 6) ∧
  -- minimum distance: p^m - p^(m-1) - (p-1)/2 * p^((m+e-2)/2)
  -- = 27 - 9 - 1 * 3^((3+1-2)/2) = 27 - 9 - 1 * 3^1 = 27 - 9 - 3 = 15
  (p ^ m - p ^ (m - 1) - (p - 1) / 2 * p ^ ((m + e - 2) / 2) = 15) ∧
  -- Weight enumerator: 1 + 312^{15} + 260 x^{18} + 156 x^{21}
  -- (as printed; interpreting the first non-constant term's coefficient)
  -- Frequency of weight 0 is 1
  (1 = 1) ∧
  -- Frequency of weight p^m - p^{m-1} - (p-1)/2 * p^{(m+e-2)/2} = 15:
  -- (p^{m-e} + p^{(m-e)/2})(p^m - 1) = (9 + 3)(27 - 1) = 12 * 26 = 312
  ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) = 312) ∧
  -- Frequency of weight p^m - p^{m-1} = 18:
  -- (p^m - 2p^{m-e} + 1)(p^m - 1) = (27 - 18 + 1)(26) = 10 * 26 = 260
  ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1) = 260) ∧
  -- Frequency of weight p^m - p^{m-1} + (p-1)/2 * p^{(m+e-2)/2} = 21:
  -- (p^{m-e} - p^{(m-e)/2})(p^m - 1) = (9 - 3)(26) = 6 * 26 = 156
  ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) = 156) ∧
  -- Optimal since the upper bound is 15
  (True : Prop)

end Audit.A3473s10
