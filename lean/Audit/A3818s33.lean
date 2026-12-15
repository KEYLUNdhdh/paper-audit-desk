import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s33

def claim_1 : Prop :=
  ∀ L m : ℕ, 0 < L → (m = 1 ∨ m = 2) →
    ∀ φ : (((Fin L × Fin L × Fin L) × Fin 2) → ZMod 2) →ₗ[ZMod 2]
        ((Fin L × Fin L × Fin L) → Fin m → ZMod 2 × ZMod 2),
    (∀ t : Fin 2,
      φ (fun g => if g.2 = t then (1 : ZMod 2) else 0) = 0) →
    φ (fun _ => (1 : ZMod 2)) = 0 →
    (∀ (shift : Fin L × Fin L × Fin L)
      (coeff : (Fin L × Fin L × Fin L) × Fin 2 → ZMod 2),
      φ (fun g => coeff (g.1 + shift, g.2)) =
        fun s => φ coeff (s + shift)) →
    2 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ)

end Audit.A3818s33
