import Mathlib

set_option autoImplicit false

namespace Audit.A3064s4

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
noncomputable def S2lam (n v : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial v : ℂ)⁻¹ * ∑ j ∈ Finset.range (v + 1),
    (Nat.choose v j : ℂ) * (-1) ^ (v - j) * (j : ℂ) ^ n * z ^ j
noncomputable def ArrayP (m v : ℕ) (x z : ℂ) : ℂ :=
  (Nat.factorial v : ℂ)⁻¹ * ∑ j ∈ Finset.range (v + 1),
    (Nat.choose v j : ℂ) * (-1) ^ (v - j) * z ^ j * (x + (j : ℂ)) ^ m
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ z : ℂ, z ≠ 0 →
    S2lam n k (z ^ 3) =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose n l : ℂ) * (Nat.choose k j : ℂ) *
          (z ^ (2 * (k : ℤ) - 2 * (j : ℤ)) * (Nat.factorial j : ℂ) / (3 : ℂ) ^ n) *
          y1 l j z * ArrayP (n - l) k ((2 * (k : ℤ) - 2 * (j : ℤ) : ℂ)) z

end Audit.A3064s4
