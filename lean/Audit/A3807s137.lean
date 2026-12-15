import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s137

noncomputable def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 4 →
    ∀ (n : ℕ), Odd n →
      ∀ (κ ω : F), κ ≠ 0 → ω ^ 2 + ω + 1 = 0 → (κ = 1 ∨ κ = ω ∨ κ = ω ^ 2) →
        ∀ (g : Polynomial F), (∀ j : ℕ, n ≤ j → g.coeff j = 0) →
          Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C κ})
            (Polynomial.C (κ * (g.coeff 0) ^ 2) +
              ∑ j ∈ Finset.Ico 1 n, Polynomial.C ((g.coeff (n - j)) ^ 2) * Polynomial.X ^ j) =
            Polynomial.aeval
              (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C κ})
                (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1)))
              (Polynomial.map (frobenius F 2) g)

end Audit.A3807s137
