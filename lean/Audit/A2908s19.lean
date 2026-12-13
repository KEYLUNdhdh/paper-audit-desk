import Mathlib

set_option autoImplicit false

namespace Audit.A2908s19

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (Nat.factorial (2 * k) : ℂ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
      ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
        (((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℂ) ^ n) *
        lam ^ ((2 * (l : ℤ) - (j : ℤ) : ℤ))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < k → lam ≠ 0 →
    y2 (n + 1) k lam = (k : ℂ) * y2 n k lam - y2 n (k - 1) lam -
      lam⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℂ) * (-1) ^ (n - j) * y2 j (k - 1) lam

end Audit.A2908s19
