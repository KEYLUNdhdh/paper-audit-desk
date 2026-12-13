import Mathlib

set_option autoImplicit false

namespace Audit.A3064s3

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
noncomputable def S2lam (n v : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial v : ℂ)⁻¹ * ∑ j ∈ Finset.range (v + 1),
    (Nat.choose v j : ℂ) * (-1) ^ (v - j) * (j : ℂ) ^ n * z ^ j
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ z : ℂ, z ≠ 0 →
    S2lam n k (z ^ 2) =
      (Nat.factorial k : ℂ) / (2 : ℂ) ^ n *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * S2lam l k z * y1 (n - l) k z

end Audit.A3064s3
