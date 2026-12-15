import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3902

open scoped Matrix

/- Lemma 5.4 (lem:special matrix rank 2) of 1505.03373.
   x, y, z range over the three values 0 and plus/minus the imaginary unit;
   the printed 4 by 4 Hermitian matrix has rank two exactly in the seven
   listed configurations. -/

def specialH (x y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 1;
     1, 0, x, -y;
     1, -x, 0, z;
     1, y, -z, 0]

def claim_2 : Prop :=
  ∀ x y z : ℂ,
    (x = 0 ∨ x = Complex.I ∨ x = -Complex.I) →
    (y = 0 ∨ y = Complex.I ∨ y = -Complex.I) →
    (z = 0 ∨ z = Complex.I ∨ z = -Complex.I) →
    (Matrix.rank (specialH x y z) = 2 ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = 0 ∧ y = Complex.I ∧ z = -Complex.I) ∨
      (x = 0 ∧ y = -Complex.I ∧ z = Complex.I) ∨
      (x = Complex.I ∧ y = 0 ∧ z = -Complex.I) ∨
      (x = Complex.I ∧ y = -Complex.I ∧ z = 0) ∨
      (x = -Complex.I ∧ y = 0 ∧ z = Complex.I) ∨
      (x = -Complex.I ∧ y = Complex.I ∧ z = 0))

end Audit.A3902
