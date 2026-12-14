import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s17

def claim_1 : Prop :=
  ∀ (n d : ℕ) (θ : Fin (d+1) → ℝ) (P Q : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (t : ℝ),
    -- X is distance-regular with n vertices, diameter d
    -- M(t) is the mixing matrix
    -- eigenvalue formula: M(t) E_ℓ = (eigenvalue) E_ℓ where
    -- eigenvalue = ∑_{k=0}^d (1/n²) (∑_{r=0}^d e^{iθᵣt} Q_{kr}) (∑_{j=0}^d conj(e^{iθⱼt}) Q_{kj}) P_{ℓk}
    ∀ ℓ : Fin (d+1),
      (∑ k : Fin (d+1),
        (1 / (n : ℝ)^2) *
        (∑ r : Fin (d+1),
          Complex.exp (Complex.I * (θ r * t) : ℂ) * (Q k r : ℂ)) *
        (∑ j : Fin (d+1),
          Complex.exp (-Complex.I * (θ j * t) : ℂ) * (Q k j : ℂ)) *
        (P ℓ k : ℂ)).re =
      (∑ k : Fin (d+1),
        (1 / (n : ℝ)^2) *
        ((∑ r : Fin (d+1),
          Complex.exp (Complex.I * (θ r * t) : ℂ) * (Q k r : ℂ)) *
        (∑ j : Fin (d+1),
          star (Complex.exp (Complex.I * (θ j * t) : ℂ)) * (Q k j : ℂ))) *
        (P ℓ k : ℂ)).re

end Audit.A3528s17
