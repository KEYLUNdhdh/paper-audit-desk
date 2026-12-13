import Mathlib

set_option autoImplicit false

namespace Audit.A3132s14

def C1 {n : ℕ} (t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  (t.2.1, t.1, t.1⁻¹ * t.2.1⁻¹)

def C2 {n : ℕ} (t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  (t.1⁻¹, t.1⁻¹ * t.2.1, t.2.1⁻¹ * t.1 ^ 2)

def claim_1 : Prop :=
  ∀ (n : ℕ) (t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
    t.1 * t.2.1 * t.2.2 = 1 →
    C1 (C1 t) = t ∧ C2 (C2 t) = t ∧ C1 (C2 (C1 t)) = C2 (C1 (C2 t))

end Audit.A3132s14
