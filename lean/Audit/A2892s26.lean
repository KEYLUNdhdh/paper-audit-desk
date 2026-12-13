import Mathlib

set_option autoImplicit false

namespace Audit.A2892s26

noncomputable def qFun (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
def sigma1 (k : ℕ) : ℤ := ∑ d ∈ k.divisors, (d : ℤ)
noncomputable def E2nLeft (E2 : ℂ → ℂ) (n : ℤ) (τ : ℂ) : ℂ :=
  ((n : ℂ) - 1)⁻¹ * (E2 ((n : ℂ) * τ) - E2 τ)
noncomputable def E2nSeries (n : ℤ) (τ : ℂ) : ℂ :=
  1 + (24 / ((n : ℂ) - 1)) * ∑' k : ℕ, (sigma1 k : ℂ) * ((qFun τ) ^ k - (qFun τ) ^ (n.toNat * k))
def claim_1 : Prop :=
  ∀ (E2 : ℂ → ℂ) (n : ℤ), 1 < n → ∀ τ : ℂ, 0 < τ.im →
    E2nLeft E2 n τ = E2nSeries n τ ∧
    DifferentiableAt ℂ (E2nLeft E2 n) τ ∧
    (∀ a b c d : ℤ, a * d - b * c = 1 → n ∣ c → ∀ τ : ℂ, 0 < τ.im → (c : ℂ) * τ + d ≠ 0 →
      E2nLeft E2 n (((a : ℂ) * τ + b) / ((c : ℂ) * τ + d)) = (((c : ℂ) * τ + d) ^ 2) * E2nLeft E2 n τ)

end Audit.A2892s26
