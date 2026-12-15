import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s6

noncomputable def claim_1 : Prop :=
  ∀ (p q m s r n₁ n₂ N₁ N₂ N₀ d₁ d₂ d : ℕ) (η : ℕ → ℕ → ℂ),
    p.Prime → 0 < s → q = p ^ s → 0 < m → r = q ^ m →
    r - 1 = n₁ * N₁ → r - 1 = n₂ * N₂ → Nat.gcd n₁ n₂ = 1 →
    (q - 1) ∣ (r - 1) → N₀ = (r - 1) / (q - 1) →
    d₁ = Nat.gcd N₀ N₁ → d₂ = Nat.gcd N₀ N₂ → d₂ ∣ N₀ * N₂ →
    d = Nat.gcd ((N₀ * N₂) / d₂) N₁ →
    ∃ table : List (ℂ × ℚ),
      ((0 : ℂ), (1 : ℚ)) ∈ table ∧
      (∀ j : ℕ, j < d₁ →
        (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₁ * n₂ / (q * N₁) * η d₁ j,
          ((r : ℚ) - 1) / d₁) ∈ table) ∧
      (∀ j : ℕ, j < d₂ →
        (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₂ * n₁ / (q * N₂) * η d₂ j,
          ((r : ℚ) - 1) / d₂) ∈ table) ∧
      (∀ j k : ℕ, j < N₂ → k < d →
        (((q : ℂ) - 1) * n₁ * n₂ / q -
            ((q : ℂ) - 1) * d * d₂ / (q * N₁ * N₂) *
              (∑ i ∈ Finset.range (N₂ / d₂), η N₂ (N₀ * i + j) * η d (N₀ * i + k)),
          ((r : ℚ) - 1) ^ 2 / (d * N₂)) ∈ table)

end Audit.A3070s6
