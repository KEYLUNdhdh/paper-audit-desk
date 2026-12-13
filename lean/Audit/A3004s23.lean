import Mathlib

set_option autoImplicit false

namespace Audit.A3004s23

def epsApply (e : ℤ) (t : ℚ) : ℚ :=
  if e = -1 then 1 - t else t

def xvec (x1 x2 x3 : ℚ) : Fin 3 → ℚ :=
  fun i => if i = 0 then x1 else if i = 1 then x2 else x3

def transformed (σ : Equiv.Perm (Fin 3)) (eps : Fin 3 → ℤ)
    (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => epsApply (eps (σ i)) (x (σ i))

def polyVal (y : Fin 3 → ℚ) : ℚ :=
  (1 - y 0 * (1 - y 1)) *
  (1 - (1 - y 0) * (1 - y 1)) *
  (1 - y 0 * (1 - y 2)) *
  (1 - (1 - y 0) * (1 - y 2)) *
  (1 - y 1 * (1 - y 2)) *
  (1 - (1 - y 1) * (1 - y 2))

def claim_1 : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (eps : Fin 3 → ℤ),
    (∀ i, eps i = 1 ∨ eps i = -1) →
    ∀ x1 x2 x3 : ℚ,
      x3 = (1 - x2)⁻¹ →
      x1 = (x2)⁻¹ →
      polyVal (transformed σ eps (xvec x1 x2 x3)) = 0

end Audit.A3004s23
