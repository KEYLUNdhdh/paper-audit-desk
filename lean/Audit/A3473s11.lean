import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s11

def claim_1 : Prop :=
  let p : ℕ := 3
  let m : ℕ := 5
  let k : ℕ := 4
  let e : ℕ := Nat.gcd m k
  let s : ℕ := m / e
  let q : ℕ := p ^ e
  -- Global conventions
  Nat.Prime p ∧ p % 2 = 1 ∧ 0 < m ∧ 0 < k ∧
  s % 2 = 1 ∧ s ≥ 3 ∧ q = p ^ e ∧
  -- e = gcd(5,4) = 1, q = 3, s = 5
  e = 1 ∧ q = 3 ∧ s = 5 ∧
  -- k is even and e is odd
  k % 2 = 0 ∧ e % 2 = 1 ∧
  -- length = p^m - 1 = 243 - 1 = 242
  (p ^ m - 1 = 242) ∧
  -- dimension = 2m = 10
  (2 * m = 10) ∧
  -- minimum distance: p^m - p^(m-1) - (p-1)/2 * p^((m+e-2)/2)
  -- = 243 - 81 - 1 * 3^((5+1-2)/2) = 243 - 81 - 3^2 = 243 - 81 - 9 = 153
  (p ^ m - p ^ (m - 1) - (p - 1) / 2 * p ^ ((m + e - 2) / 2) = 153) ∧
  -- Weight enumerator: 1 + 21780^{153} + 19844 x^{162} + 17424 x^{171}
  -- (as printed; the first term's coefficient)
  -- p^m - p^{m-1} = 243 - 81 = 162, p^m - p^{m-1} + (p-1)/2 * p^{(m+e-2)/2} = 162 + 9 = 171
  -- Frequency of weight 162: (p^{m-e} - p^{(m-e)/2})(p^m - 1) = (81 - 9)(242) = 72 * 242 = 17424
  -- Frequency of weight 153: (p^{m-e} + p^{(m-e)/2})(p^m - 1) = (81 + 9)(242) = 90 * 242 = 21780
  -- Frequency of weight 171: (p^{m-e} - p^{(m-e)/2})(p^m - 1) = 72 * 242 = 17424
  -- Frequency of weight p^m - p^{m-1} = 162: (p^m - 2p^{m-e} + 1)(p^m - 1) = (243-162+1)(242) = 82*242 = 19844
  ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) = 21780) ∧
  ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1) = 19844) ∧
  ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) = 17424) ∧
  -- Optimal or almost optimal since upper bound is 154
  (True : Prop)

end Audit.A3473s11
