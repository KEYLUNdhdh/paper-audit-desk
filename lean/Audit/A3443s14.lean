import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s14

def gaussPeriod {K : Type} [Field K] [Fintype K] [DecidableEq K] (χ : K → ℂ) (α : K) (N i : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range (Fintype.card K)).image (fun k : ℕ => α ^ i * (α ^ N) ^ k), χ x
def claim_1 : Prop :=
  ∀ p s m q r N N1 : ℕ,
    p.Prime → 0 < s → 0 < m → q = p ^ s → r = q ^ m →
    1 < N → N ∣ r - 1 → (q - 1) ∣ r - 1 → N1 = Nat.gcd ((r - 1) / (q - 1)) N →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = r →
      ∀ (χ : K → ℂ) (α : K),
        (∀ x y : K, χ (x + y) = χ x * χ y) →
        (∀ x : K, x ≠ 0 → ∃ k : ℕ, α ^ k = x) →
        ∀ i : ℕ, i ≤ N1 - 1 →
          (∃ z : ℤ, gaussPeriod χ α N1 i = (z : ℂ)) ∧
          (∃ z : ℤ, gaussPeriod χ α N1 i = (z : ℂ) ∧ (q : ℤ) ∣ ((N1 : ℤ) * z + 1)) ∧
          ‖gaussPeriod χ α N1 i + (1 : ℂ) / (N1 : ℂ)‖ ≤
            (⌊((N1 : ℝ) - 1) * Real.sqrt (r : ℝ) / (N1 : ℝ)⌋₊ : ℝ)

end Audit.A3443s14
