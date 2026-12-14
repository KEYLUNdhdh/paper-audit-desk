import Mathlib

set_option autoImplicit false

namespace Audit.A3331s5

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ))
def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    (∀ z : ℂ, (∀ n : ℕ, z ≠ (-(n : ℂ))) → (∀ n : ℕ, z ≠ (1 / (lam : ℂ) + (n : ℂ))) →
      DifferentiableAt ℂ (degGamma lam) z) ∧
    (∀ n : ℕ,
      Filter.Tendsto (fun z : ℂ => (z - (-(n : ℂ))) * degGamma lam z)
        (nhdsWithin (-(n : ℂ)) {(-(n : ℂ))}ᶜ)
        (nhds ((-1 : ℂ) ^ n * (lam : ℂ) ^ (n : ℂ) * Complex.Gamma (1 / (lam : ℂ) + (n : ℂ)) /
          ((Nat.factorial n : ℂ) * Complex.Gamma (1 / (lam : ℂ))))) ∧
      ((-1 : ℂ) ^ n * (lam : ℂ) ^ (n : ℂ) * Complex.Gamma (1 / (lam : ℂ) + (n : ℂ)) /
          ((Nat.factorial n : ℂ) * Complex.Gamma (1 / (lam : ℂ)))) ≠ 0) ∧
    (∀ n : ℕ,
      Filter.Tendsto (fun z : ℂ => (z - (1 / (lam : ℂ) + (n : ℂ))) * degGamma lam z)
        (nhdsWithin (1 / (lam : ℂ) + (n : ℂ)) {(1 / (lam : ℂ) + (n : ℂ))}ᶜ)
        (nhds ((-1 : ℂ) ^ ((n : ℤ) - 1) * (lam : ℂ) ^ (-(n : ℂ) - 1 / (lam : ℂ)) *
          Complex.Gamma (1 / (lam : ℂ) + (n : ℂ)) /
          ((Nat.factorial n : ℂ) * Complex.Gamma (1 / (lam : ℂ))))) ∧
      ((-1 : ℂ) ^ ((n : ℤ) - 1) * (lam : ℂ) ^ (-(n : ℂ) - 1 / (lam : ℂ)) *
          Complex.Gamma (1 / (lam : ℂ) + (n : ℂ)) /
          ((Nat.factorial n : ℂ) * Complex.Gamma (1 / (lam : ℂ)))) ≠ 0)

end Audit.A3331s5
