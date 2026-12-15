import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s9

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    q % 2 = 1 → q % 3 = 2 →
    ∀ (a : Fin (q - 1) → K), Function.Injective a → (∀ i, a i ≠ 0) →
      ∏ p ∈ Finset.univ.filter (fun p : Fin (q - 1) × Fin (q - 1) => p.1 < p.2),
        (a p.2 - a p.1) * ((a p.2)⁻¹ - (a p.1)⁻¹) = 1

end Audit.A3912s9
