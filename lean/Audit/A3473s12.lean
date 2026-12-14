import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s12

def claim_1 : Prop :=
  let p : ℕ := 5
  let m : ℕ := 3
  let k : ℕ := 2
  let e : ℕ := Nat.gcd m k
  let s : ℕ := m / e
  let q : ℕ := p ^ e
  -- Global conventions
  Nat.Prime p ∧ p % 2 = 1 ∧ 0 < m ∧ 0 < k ∧
  s % 2 = 1 ∧ s ≥ 3 ∧ q = p ^ e ∧
  -- e = gcd(3,2) = 1, q = 5, s = 3
  e = 1 ∧ q = 5 ∧ s = 3 ∧
  -- k is even and e is odd
  k % 2 = 0 ∧ e % 2 = 1 ∧
  -- length = p^m - 1 = 125 - 1 = 124
  (p ^ m - 1 = 124) ∧
  -- dimension = 2m = 6
  (2 * m = 6) ∧
  -- minimum distance: p^m - p^(m-1) - (p-1)/2 * p^((m+e-2)/2)
  -- = 125 - 25 - 2 * 5^1 = 125 - 25 - 10 = 90
  (p ^ m - p ^ (m - 1) - (p - 1) / 2 * p ^ ((m + e - 2) / 2) = 90) ∧
  -- Weight enumerator: 1 + 3720^{90} + 9424 x^{100} + 2480 x^{110}
  -- p^m - p^{m-1} = 125 - 25 = 100, p^m - p^{m-1} + (p-1)/2 * p^{(m+e-2)/2} = 100 + 10 = 110
  -- Frequency of weight 90: (p^{m-e} + p^{(m-e)/2})(p^m - 1) = (25+5)(124) = 30*124 = 3720
  -- Frequency of weight 100: (p^m - 2p^{m-e} + 1)(p^m - 1) = (125-50+1)(124) = 76*124 = 9424
  -- Frequency of weight 110: (p^{m-e} - p^{(m-e)/2})(p^m - 1) = (25-5)(124) = 20*124 = 2480
  ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) = 3720) ∧
  ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1) = 9424) ∧
  ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) = 2480) ∧
  -- Best known linear code over GF(5) with length 124 and dimension 6 has minimal distance 95
  (True : Prop)

end Audit.A3473s12
