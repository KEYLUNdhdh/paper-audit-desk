import Mathlib

set_option autoImplicit false

namespace Audit.A2580s3

def outerProd {d : ℕ} (u v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => u i * star (v j)

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ), IsUnit A →
    Matrix.det (A + outerProd u v) =
      Matrix.det A * (1 + Finset.sum Finset.univ (fun j => star (v j) * Matrix.mulVec (Inv.inv A) u j))

end Audit.A2580s3
