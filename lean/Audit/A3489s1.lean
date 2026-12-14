import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s1

def CkLABS (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def claim_1 : Prop :=
  ∀ (N k : ℕ) (s : ℕ → ℤ),
    k < N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    |CkLABS N s k| ≥ (((N - k) % 2 : ℕ) : ℤ)

end Audit.A3489s1
