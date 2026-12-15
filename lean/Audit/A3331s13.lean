import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s13

def claim_1 : Prop :=
∀ z : ℂ, (∀ k : ℕ, z ≠ -((k : ℂ))) →
  Complex.Gamma z =
    (1 / z) * ∏' n : ℕ, ((1 + 1 / (((n + 1 : ℕ) : ℂ))) ^ z *
      (1 + z / (((n + 1 : ℕ) : ℂ)))⁻¹) ∧
  Filter.Tendsto
    (fun m : ℕ => ((Nat.factorial (m - 1) : ℂ) /
      (∏ k ∈ Finset.range m, (z + ((k : ℂ)))) * ((m : ℂ) ^ z)))
    Filter.atTop (nhds (Complex.Gamma z))

end Audit.A3331s13
