import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s19

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
  ∀ (z : ℂ),
    (∀ n : ℕ, z ≠ -(n : ℂ)) →
    (∀ n : ℕ, z ≠ (lam : ℂ)⁻¹ + (n : ℂ)) →
    ∃ L : ℂ,
      Filter.Tendsto
        (fun m : ℕ => ∏ n ∈ Finset.Icc 1 m,
          (m : ℂ) ^ (-(lam : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((lam : ℂ)⁻¹ - z) / (n : ℂ)))
        Filter.atTop (nhds L) ∧
      1 / ((lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((lam : ℂ)⁻¹ - z) / Complex.Gamma ((lam : ℂ)⁻¹)) =
        (lam : ℂ) ^ z * z * ((lam : ℂ)⁻¹ - z) * Complex.Gamma ((lam : ℂ)⁻¹) * L

end Audit.A3331s19
