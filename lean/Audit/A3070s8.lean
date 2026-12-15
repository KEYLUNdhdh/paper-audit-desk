import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s8

noncomputable def claim_1 : Prop :=
  ∀ (p q m s r n₁ n₂ N₁ N₂ N₀ d₁ d₂ d : ℕ) (η : ℕ → ℕ → ℂ) (ηq : ℕ → ℕ → ℂ),
    p.Prime → 0 < s → q = p ^ s → 0 < m → r = q ^ m →
    r - 1 = n₁ * N₁ → r - 1 = n₂ * N₂ → Nat.gcd n₁ n₂ = 1 →
    (q - 1) ∣ (r - 1) → N₀ = (r - 1) / (q - 1) →
    d₁ = Nat.gcd N₀ N₁ → d₂ = Nat.gcd N₀ N₂ → d₂ ∣ N₀ * N₂ →
    d = Nat.gcd ((N₀ * N₂) / d₂) N₁ →
    ∃ table : List (ℂ × ℚ),
      ((0 : ℂ), (1 : ℚ)) ∈ table ∧
      (((n₁ : ℂ) * n₂), ((q : ℚ) - 1)) ∈ table ∧
      (∀ j : ℕ, j < d₂ →
        (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₂ * n₁ / (q * N₂) * η d₂ j,
          ((r : ℚ) - 1) / d₂) ∈ table) ∧
      (∀ j k : ℕ, j < N₂ → k < N₂ / d₂ →
        (((q : ℂ) - 1) * n₁ * n₂ / q -
            (n₁ / q) * (∑ i ∈ Finset.range (N₂ / d₂),
              η N₂ (N₀ * i + j) * ηq (N₂ / d₂) (i + k)),
          (d₂ * ((q : ℚ) - 1) * (r - 1)) / N₂ ^ 2) ∈ table) ∧
      (∀ j : ℕ, j < d₁ →
        (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₁ * n₂ / (q * N₁) * η d₁ j,
          ((r : ℚ) - 1) / d₁) ∈ table) ∧
      (∀ j k : ℕ, j < N₁ → k < N₁ / d₁ →
        (((q : ℂ) - 1) * n₁ * n₂ / q -
            (n₂ / q) * (∑ i ∈ Finset.range (N₁ / d₁),
              η N₁ (N₀ * i + j) * ηq (N₁ / d₁) (i + k)),
          (d₁ * ((q : ℚ) - 1) * (r - 1)) / N₁ ^ 2) ∈ table) ∧
      (∀ j k : ℕ, j < N₂ → k < d →
        (((q : ℂ) - 1) * n₁ * n₂ / q -
            ((q : ℂ) - 1) * d * d₂ / (q * N₁ * N₂) *
              (∑ i ∈ Finset.range (N₂ / d₂), η N₂ (N₀ * i + j) * η d (N₀ * i + k)),
          ((r : ℚ) - 1) ^ 2 / (d * N₂)) ∈ table) ∧
      (∀ j k l : ℕ, j < N₁ → k < N₂ → l < (N₁ * N₂) / (d * d₂) →
        (((q : ℂ) - 1) * n₁ * n₂ / q -
            (1 / q) * (∑ i ∈ Finset.range (N₂ / d₂), ∑ i' ∈ Finset.range (N₁ / d),
              η N₂ (N₀ * i + k) *
                η N₁ (N₀ * (i + (N₂ / d₂) * i') + j) *
                ηq ((N₁ * N₂) / (d * d₂)) (i + (N₂ / d₂) * i' + l)),
          (d * d₂ * ((q : ℚ) - 1) * (r - 1) ^ 2) / (N₁ ^ 2 * N₂ ^ 2)) ∈ table)

end Audit.A3070s8
