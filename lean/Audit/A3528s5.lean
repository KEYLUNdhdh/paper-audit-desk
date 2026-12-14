import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s5

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (belongs_to_scheme : SimpleGraph V → Prop)
    (admits_pst : SimpleGraph V → Prop)
    (eigenvalues : SimpleGraph V → Set ℝ),
    belongs_to_scheme X ∧ admits_pst X →
    ∀ ev ∈ eigenvalues X, ∃ z : ℤ, ev = (z : ℝ)

end Audit.A3528s5
