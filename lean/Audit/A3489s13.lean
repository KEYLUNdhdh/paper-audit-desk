import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s13

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)
def claim_1 : Prop :=
  ∀ (N k : ℕ) (s : ℕ → ℤ),
    0 < k → k ≤ N →
    Ck N s k =
      ∑ j ∈ Finset.Icc 1 k,
        ∑ q ∈ Finset.Icc 1 ((N - j) / k),
          s (j + (q - 1) * k) * s (j + q * k)

end Audit.A3489s13
