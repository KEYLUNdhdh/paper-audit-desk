import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s22

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = 25)
    (ξ : F) (hξ : orderOf ξ = 24),
    -- Table 5, row λ = ξ^5:
    ((Polynomial.X : Polynomial F) ^ 20 - Polynomial.C (ξ ^ 5) =
      ((Polynomial.X : Polynomial F) ^ 4 - Polynomial.C (ξ ^ 5)) ^ 5) ∧
    -- Table 6, row λ = ξ^18:
    ((Polynomial.X : Polynomial F) ^ 20 - Polynomial.C (ξ ^ 18) =
      ((Polynomial.X : Polynomial F) ^ 2 - Polynomial.C (ξ ^ 18)) ^ 5 *
      ((Polynomial.X : Polynomial F) ^ 2 + Polynomial.C (ξ ^ 18)) ^ 5) ∧
    -- Table 6, row λ = ξ^22:
    ((Polynomial.X : Polynomial F) ^ 20 - Polynomial.C (ξ ^ 22) =
      ((Polynomial.X : Polynomial F) ^ 2 - Polynomial.C (ξ ^ 11)) ^ 5 *
      ((Polynomial.X : Polynomial F) ^ 2 + Polynomial.C (ξ ^ 11)) ^ 5)

end Audit.A3537s22
