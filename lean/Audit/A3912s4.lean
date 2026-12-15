import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s4

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
    ∀ (coeff : Fin n → R) (X : Fin n → R) (Y : Fin n → R),
      Matrix.det (Matrix.of fun i j : Fin n =>
        Polynomial.eval (X i * Y j)
          (∑ t : Fin n, Polynomial.C (coeff t) * Polynomial.X ^ t.val))
        = (∏ i : Fin n, coeff i)
          * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) * (Y j - Y i)

end Audit.A3912s4
