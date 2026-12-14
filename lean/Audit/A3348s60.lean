import Mathlib

set_option autoImplicit false

namespace Audit.A3348s60

def TermSeq (q p k c j : ℕ) : ℝ :=
  (Nat.choose (k + c - 2 - j) (c - 2) : ℝ) * (Nat.choose (q / p - 1) (j / p) : ℝ)
def RCVal (q p k c : ℕ) : ℝ :=
  -∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j / p) * TermSeq q p k c j
def claim_1 : Prop :=
  ∀ (q p k c : ℕ),
    0 < p → p < q → 2 ≤ c →
    RCVal q p k c ≤
      (p : ℝ) * ((Finset.range (k + 1)).sup' (by simp) (fun j => TermSeq q p k c j))

end Audit.A3348s60
