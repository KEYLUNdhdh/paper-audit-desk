import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s6

def claim_1 : Prop :=
  ∀ (n : ℕ) (c : ℕ)
    (is_distance_regular_cover_Kn : ℕ → ℕ → ℕ → SimpleGraph (Fin (2 * n)) → Prop)
    (delta_param : ℕ → ℕ → ℕ → ℤ)
    (admits_pst : SimpleGraph (Fin (2 * n)) → Prop)
    (X : SimpleGraph (Fin (2 * n))),
    is_distance_regular_cover_Kn n 2 c X ∧ delta_param n 2 c = 0 →
    ¬ admits_pst X

end Audit.A3528s6
