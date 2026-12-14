import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s18

def claim_1 : Prop :=
  ∀ z : ℝ,
    (Real.pi ^ 4)⁻¹ *
        ∫ k1 in (0 : ℝ)..Real.pi,
          ∫ k2 in (0 : ℝ)..Real.pi,
            ∫ k3 in (0 : ℝ)..Real.pi,
              ∫ k4 in (0 : ℝ)..Real.pi,
                (1 - z * (Real.cos k1 * Real.cos k2 * Real.cos k3 * Real.cos k4 +
                  Real.sin k1 * Real.sin k2 * Real.sin k3 * Real.sin k4))⁻¹ =
      ∑' n : ℕ,
        ((Nat.choose (2 * n) n : ℝ) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) ^ 2 *
              (Nat.choose (2 * j) j : ℝ) *
              (Nat.choose (2 * n - 2 * j) (n - j) : ℝ)) *
          z ^ (2 * n)

end Audit.A3420s18
