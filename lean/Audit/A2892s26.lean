import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s26

noncomputable def sigma1Fun (k : ℕ) : ℂ :=
  ∑ d ∈ k.divisors, (d : ℂ)

noncomputable def qOf (τ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * τ)

noncomputable def E2fun (τ : ℂ) : ℂ :=
  1 - 24 * ∑' k : ℕ, if k = 0 then 0 else sigma1Fun k * (qOf τ) ^ k

noncomputable def E2nFun (n : ℕ) (τ : ℂ) : ℂ :=
  (1 / ((n : ℂ) - 1)) * (E2fun ((n : ℂ) * τ) - E2fun τ)

def claim_1 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∀ τ : ℂ, 0 < τ.im →
      E2fun τ = 1 - 24 * ∑' k : ℕ, if k = 0 then 0 else sigma1Fun k * (qOf τ) ^ k) ∧
    (∀ τ : ℂ, 0 < τ.im →
      E2nFun n τ = (1 / ((n : ℂ) - 1)) * (E2fun ((n : ℂ) * τ) - E2fun τ)) ∧
    (∀ τ : ℂ, 0 < τ.im →
      E2nFun n τ =
        1 + (24 / ((n : ℂ) - 1)) *
          ∑' k : ℕ, if k = 0 then 0 else
            sigma1Fun k * ((qOf τ) ^ k - (qOf τ) ^ (n * k))) ∧
    DifferentiableOn ℂ (E2nFun n) {τ : ℂ | 0 < τ.im} ∧
    ∀ a b c d : ℤ, a * d - b * c = 1 → (n : ℤ) ∣ c →
      ∀ τ : ℂ, 0 < τ.im → (c : ℂ) * τ + (d : ℂ) ≠ 0 →
        E2nFun n (((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ))) =
          ((c : ℂ) * τ + (d : ℂ)) ^ 2 * E2nFun n τ

end Audit.A2892s26
