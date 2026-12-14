import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s19

def binomialPMF (N : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)

def claim_1 : Prop :=
  ∀ (N : ℕ) (p : ℝ),
    0 ≤ p ∧ p ≤ 1 →
      ∑ j ∈ Finset.range N, binomialPMF N p j = 1

end Audit.A3506s19
