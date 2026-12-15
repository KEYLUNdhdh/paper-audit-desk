import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s8

structure Character (G : Type*) [AddCommGroup G] where
  toFun : G → Complexˣ
  map_add' : ∀ x y : G, toFun (x + y) = toFun x * toFun y
  map_zero' : toFun 0 = 1

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Finite G]
    (χ : Character G)
    (h : ∀ g : G, g ≠ 0 → g + g = 0),
    ∀ g : G,
      χ.toFun g ^ 2 = χ.toFun (g + g) ∧
      χ.toFun (g + g) = χ.toFun 0 ∧
      χ.toFun 0 = 1 ∧
      (χ.toFun g = 1 ∨ χ.toFun g = -1)

end Audit.A3914s8
