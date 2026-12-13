import Mathlib

set_option autoImplicit false

namespace Audit.A3040s1

def SameCycleType {n : ℕ} (α α' : Equiv.Perm (Fin n)) : Prop :=
  Equiv.Perm.cycleType α = Equiv.Perm.cycleType α'

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ α α' : Equiv.Perm (Fin n),
    SameCycleType α α' ↔ ∃ σ : Equiv.Perm (Fin n), α' = σ * α * σ⁻¹

end Audit.A3040s1
