import Mathlib

set_option autoImplicit false

namespace Audit.A2678s3

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsUnit A) (u v : Fin d → ℂ),
    Matrix.det (A + Matrix.of fun i j => u i * star (v j)) =
      A.det * (1 + ∑ i, ∑ j, star (v i) * (A⁻¹ i j * u j))

end Audit.A2678s3
