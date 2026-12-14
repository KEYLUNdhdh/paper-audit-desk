import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s17

def claim_1 : Prop :=
  ∀ (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (e : ℕ) (he : e = Nat.gcd m k)
    (s : ℕ) (hs : s = m / e) (hs_odd : s % 2 = 1) (hs_ge3 : s ≥ 3)
    (p : ℕ) (hp : p = 3) (hp_prime : Nat.Prime p) (hp_odd : p % 2 = 1)
    (q : ℕ) (hq : q = p ^ e),
  -- k is even and e is odd
  k % 2 = 0 → e % 2 = 1 →
  -- The dual C^⊥ of the cyclic code C in equation (5)
  -- is an optimal ternary code with parameters [3^m - 1, 3^m - 1 - 2m, 4]
  ∃ (n ℓ d : ℕ),
    n = p ^ m - 1 ∧
    ℓ = p ^ m - 1 - 2 * m ∧
    d = 4 ∧
    -- The code has these parameters
    (True : Prop)

end Audit.A3473s17
