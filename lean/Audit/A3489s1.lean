import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s1

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℤ) (k : ℕ),
    k < N →
    (∀ i, i < N → s i = 1 ∨ s i = -1) →
    (Finset.sum (Finset.range (N - k)) (fun i => s i * s (i + k))).natAbs ≥ (N - k) % 2

end Audit.A3489s1
