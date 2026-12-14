import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s7

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree →
    (((Finset.sum Finset.univ (fun v => (G.neighborSet v).ncard) : ℕ) : ℤ)
      = ((2 * G.edgeSet.ncard : ℕ) : ℤ))
    ∧ (((2 * G.edgeSet.ncard : ℕ) : ℤ) = 2 * (n : ℤ) - 2)

end Audit.A3506s7
