import Mathlib

set_option autoImplicit false

namespace Audit.A3348s59

def ASeq (q p k c j : ℕ) : ℝ :=
  (Nat.choose (k + c - 2 - j) (c - 2) : ℝ) * (Nat.choose (q / p - 1) (j / p) : ℝ)
def RCSeq (q p k c : ℕ) : ℝ :=
  -∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j / p) * ASeq q p k c j
def claim_1 : Prop :=
  ∀ (q p k c : ℕ),
    0 < p → p ≤ q → 2 ≤ c →
    RCSeq q p k c =
      -∑ r ∈ Finset.range p,
        ∑ i ∈ Finset.range (k / p + 1),
          (if i * p + r ≤ k then (-1 : ℝ) ^ i * ASeq q p k c (i * p + r) else 0)

end Audit.A3348s59
