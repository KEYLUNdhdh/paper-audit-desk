import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s87

def IsDeepHole (n k dmin : ℕ) : Prop := dmin = n - k

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q0 : ℕ, ∀ (F : Type*) [Field F] [Fintype F] (n k du dmin : ℕ),
    n > 0 →
    1 ≤ k →
    k ≤ n →
    k ≤ du →
    du ≤ n - 1 →
    du = k + 1 →
    2 < k →
    (k : ℤ) < (Fintype.card F : ℤ) - 3 →
    (Fintype.card F : ℤ) - (n : ℤ) = (c : ℤ) →
    Q0 ≤ Fintype.card F →
    ¬ IsDeepHole n k dmin

end Audit.A3922s87
