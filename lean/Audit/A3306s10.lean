import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s10

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (r : ℕ)
    (m n : ℕ)
    (m_digits n_digits : Fin (r + 1) → ℕ),
    (∀ i, m_digits i < p) →
    (∀ i, n_digits i < p) →
    m = ∑ i : Fin (r + 1), m_digits i * p ^ (i : ℕ) →
    n = ∑ i : Fin (r + 1), n_digits i * p ^ (i : ℕ) →
    Nat.choose m n ≡ ∏ i : Fin (r + 1), Nat.choose (m_digits i) (n_digits i) [MOD p]

end Audit.A3306s10
