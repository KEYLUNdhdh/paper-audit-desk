import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s7

noncomputable def claim_1 : Prop :=
  ∀ (p q m s r n₂ N₂ N₀ d₂ : ℕ) (η : ℕ → ℕ → ℂ)
      (Fr Fq : Type) [Field Fr] [Field Fq] (Tr : Fr → Fq) (c : Fr → Fr → Fr),
    p.Prime → 0 < s → q = p ^ s → 0 < m → r = q ^ m →
    r - 1 = 1 * (r - 1) → r - 1 = n₂ * N₂ → Nat.gcd 1 n₂ = 1 →
    (q - 1) ∣ (r - 1) → N₀ = (r - 1) / (q - 1) →
    d₂ = Nat.gcd N₀ N₂ → d₂ ∣ N₀ * N₂ →
    (∀ a₁ a₂ b : Fr, Tr a₁ = Tr a₂ → c a₁ b = c a₂ b) →
    ∃ table : List (ℂ × ℚ),
      ((0 : ℂ), (1 : ℚ)) ∈ table ∧
      ((n₂ : ℂ), ((q : ℚ) - 1)) ∈ table ∧
      (∀ j : ℕ, j < d₂ →
        (((q : ℂ) - 1) * n₂ / q - ((q : ℂ) - 1) * d₂ / (q * N₂) * η d₂ j,
          ((r : ℚ) - 1) / d₂) ∈ table) ∧
      (∀ j l : ℕ, j < N₂ → l < N₂ / d₂ →
        (((q : ℂ) - 1) * n₂ / q -
            (1 / q) * (∑ i ∈ Finset.range (N₂ / d₂),
              η N₂ (N₀ * i + j) * η (N₂ / d₂) (i + l)),
          (d₂ * ((q : ℚ) - 1) * (r - 1)) / N₂ ^ 2) ∈ table)

end Audit.A3070s7
