import Mathlib

set_option autoImplicit false

namespace Audit.A2897s23

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
  ∀ (V : Type) [Fintype V], Fintype.card V = n →
  ∀ (A Amin : Set (V × V)) (y : V) (din : ℕ),
    ({z | (y, z) ∈ A}.ncard : ℚ) = 0 →
    (din : ℚ) ≤ (n : ℚ) / 2 - 1 →
    ((n : ℚ) - 1) * ((n : ℚ) / 2 - 1) ≤ (A.ncard : ℚ) →
    (Amin.ncard : ℚ) = (A.ncard : ℚ) - (din : ℚ) →
    ((n : ℚ) - 1) * ((n : ℚ) / 2 - 1) - (n : ℚ) / 2 + 1 ≤ (Amin.ncard : ℚ) ∧
    ((n : ℚ) - 1) * ((n : ℚ) / 2 - 3 / 2) < (Amin.ncard : ℚ)

end Audit.A2897s23
