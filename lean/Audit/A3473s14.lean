import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s14

def claim_1 : Prop :=
  let p : ℕ := 3
  let m : ℕ := 6
  let k : ℕ := 2
  let e : ℕ := Nat.gcd m k
  let s : ℕ := m / e
  let q : ℕ := p ^ e
  -- Global conventions
  Nat.Prime p ∧ p % 2 = 1 ∧ 0 < m ∧ 0 < k ∧
  s % 2 = 1 ∧ s ≥ 3 ∧ q = p ^ e ∧
  -- e = gcd(6,2) = 2, q = 3^2 = 9, s = 3
  e = 2 ∧ q = 9 ∧ s = 3 ∧
  -- k/e = 2/2 = 1 is odd
  (k / e) % 2 = 1 ∧
  -- length = p^m - 1 = 729 - 1 = 728
  (p ^ m - 1 = 728) ∧
  -- dimension = 2m = 12
  (2 * m = 12) ∧
  -- minimum distance: p^m - p^(m-1) - (p-1) * p^((m+e-2)/2)
  -- = 729 - 243 - 2 * 3^((6+2-2)/2) = 486 - 2 * 3^3 = 486 - 54 = 432
  (p ^ m - p ^ (m - 1) - (p - 1) * p ^ ((m + e - 2) / 2) = 432) ∧
  -- Weight enumerator: 1 + 32760^{432} + 472472 x^{486} + 26208 x^{540}
  -- p^m - p^{m-1} = 486, p^m - p^{m-1} + (p-1)*p^{(m+e-2)/2} = 486 + 54 = 540
  -- Frequency of weight 432: (1/2)(p^{m-e} + p^{(m-e)/2})(p^m - 1)
  --   = (1/2)(3^4 + 3^2)(728) = (1/2)(81+9)(728) = (1/2)(90)(728) = 32760
  -- Frequency of weight 486: (p^m - p^{m-e} + 1)(p^m - 1)
  --   = (729 - 9 + 1)(728) = 657 * 728 ... let me recheck
  --   (p^m - p^{m-e} + 1)(p^m - 1) = (729 - 3^{6-2} + 1)(728) = (729 - 81 + 1)(728) = 649*728
  -- Hmm, let me use the formula from Table 3.2 for k/e odd:
  -- Weight p^m - p^{m-1}: frequency = (p^m - p^{m-e} + 1)(p^m - 1) = (729 - 81 + 1)*728 = 649*728 = 472472
  -- Weight p^m - p^{m-1} + (p-1)*p^{(m+e-2)/2}: frequency = (1/2)(p^{m-e} - p^{(m-e)/2})(p^m - 1)
  --   = (1/2)(81 - 9)(728) = (1/2)(72)(728) = 26208
  ((1 / 2) * (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) = 32760) ∧
  ((p ^ m - p ^ (m - e) + 1) * (p ^ m - 1) = 472472) ∧
  ((1 / 2) * (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) = 26208)

end Audit.A3473s14
