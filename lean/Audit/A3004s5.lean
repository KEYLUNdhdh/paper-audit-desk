import Mathlib

set_option autoImplicit false

namespace Audit.A3004s5

def SerCoeff (e : ℤ) (m : ℤ) : ℚ :=
  if m < 0 then 0
  else if 0 ≤ e then (-1) ^ m.toNat * (Nat.choose e.toNat m.toNat : ℚ)
  else (Nat.choose (m - e - 1).toNat m.toNat : ℚ)
def claim_1 : Prop :=
  ∀ A : ℕ, ∀ P : ℤ →₀ ℚ,
    (∀ b : ℤ, P b ≠ 0 → b ≤ 2 * (A : ℤ)) →
    (∑ b ∈ P.support, P b * SerCoeff (-((A : ℤ) + 1)) ((A : ℤ) - b)) =
      ∑ b ∈ P.support, P b * SerCoeff (b - ((A : ℤ) + 1)) (A : ℤ)

end Audit.A3004s5
