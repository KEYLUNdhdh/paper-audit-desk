import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s10

def CkLABS (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def claim_1 : Prop :=
  ∀ (N k : ℕ) (s : ℕ → ℤ),
    1 ≤ k →
    k < N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    ((N : ℤ) - CkLABS N s (N - k) ≡ CkLABS N s k [ZMOD 4])

end Audit.A3489s10
