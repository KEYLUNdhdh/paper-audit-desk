import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s23

open Finset
def barT (t : ℚ) : ℚ := 1 - t
def pairProd3 (x : Fin 3 → ℚ) : ℚ :=
  (1 - x 0 * barT (x 1)) * (1 - barT (x 0) * barT (x 1)) *
    (1 - x 0 * barT (x 2)) * (1 - barT (x 0) * barT (x 2)) *
    (1 - x 1 * barT (x 2)) * (1 - barT (x 1) * barT (x 2))
def epsVal (e : ℤ) (t : ℚ) : ℚ := if e = 1 then t else 1 - t
def claim_1 : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℤ),
    (∀ j : Fin 3, e j = 1 ∨ e j = -1) →
    ∀ x : Fin 3 → ℚ, x 1 ≠ 0 → barT (x 1) ≠ 0 →
      x 2 = (barT (x 1))⁻¹ → x 0 = (x 1)⁻¹ →
      pairProd3 (fun i => epsVal (e i) (x (σ i))) = 0

end Audit.A3004s23
