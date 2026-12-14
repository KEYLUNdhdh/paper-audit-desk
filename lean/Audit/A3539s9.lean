import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s9

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m n M : ℕ),
    0 < m → 0 < n → ∀ a : Kˣ, orderOf a = M →
    ((Polynomial.X ^ m - Polynomial.C a.1) ∣ (Polynomial.X ^ n - 1) ↔ m * M ∣ n)

end Audit.A3539s9
