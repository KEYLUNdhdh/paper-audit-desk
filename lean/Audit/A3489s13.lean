import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s13

def Cval (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def chainSum (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k,
    ∑ q ∈ Finset.Icc 1 ((N - j) / k),
      s (j + (q - 1) * k) * s (j + q * k)

def claim_1 : Prop :=
  ∀ (N k : ℕ) (s : ℕ → ℤ),
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    1 ≤ k →
    k < N →
    Cval N s k = chainSum N s k

end Audit.A3489s13
