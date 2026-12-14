import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s15

def claim_1 : Prop :=
  let p : ℕ := 5
  let m : ℕ := 3
  let k : ℕ := 1
  let e : ℕ := Nat.gcd m k
  let s : ℕ := m / e
  let q : ℕ := p ^ e
  -- Global conventions
  Nat.Prime p ∧ p % 2 = 1 ∧ 0 < m ∧ 0 < k ∧
  s % 2 = 1 ∧ s ≥ 3 ∧ q = p ^ e ∧
  -- e = gcd(3,1) = 1, q = 5, s = 3
  e = 1 ∧ q = 5 ∧ s = 3 ∧
  -- k/e = 1/1 = 1 is odd
  (k / e) % 2 = 1 ∧
  -- length = p^m - 1 = 125 - 1 = 124
  (p ^ m - 1 = 124) ∧
  -- dimension = 2m = 6
  (2 * m = 6) ∧
  -- minimum distance: p^m - p^(m-1) - (p-1) * p^((m+e-2)/2)
  -- = 125 - 25 - 4 * 5^1 = 100 - 20 = 80
  (p ^ m - p ^ (m - 1) - (p - 1) * p ^ ((m + e - 2) / 2) = 80) ∧
  -- Weight enumerator: 1 + 1860^{80} + 12524 x^{100} + 1240 x^{120}
  -- p^m - p^{m-1} = 100, p^m - p^{m-1} + (p-1)*p^{(m+e-2)/2} = 100 + 20 = 120
  -- Frequency of weight 80: (1/2)(p^{m-e} + p^{(m-e)/2})(p^m - 1) = (1/2)(25+5)(124) = (1/2)(30)(124) = 1860
  -- Frequency of weight 100: (p^m - p^{m-e} + 1)(p^m - 1) = (125-25+1)(124) = 101*124 = 12524
  -- Frequency of weight 120: (1/2)(p^{m-e} - p^{(m-e)/2})(p^m - 1) = (1/2)(25-5)(124) = (1/2)(20)(124) = 1240
  ((1 / 2) * (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) = 1860) ∧
  ((p ^ m - p ^ (m - e) + 1) * (p ^ m - 1) = 12524) ∧
  ((1 / 2) * (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) = 1240)

end Audit.A3473s15
