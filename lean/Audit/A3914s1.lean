import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s1

noncomputable def dimSub {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X
noncomputable def distZ {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (dimSub (X ⊔ Y) : ℤ) - (dimSub (X ⊓ Y) : ℤ)
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)),
    dimSub (X ⊔ Y) = dimSub X + dimSub Y - dimSub (X ⊓ Y) ∧
    distZ X Y = (dimSub X : ℤ) + (dimSub Y : ℤ) - 2 * (dimSub (X ⊓ Y) : ℤ)

end Audit.A3914s1
