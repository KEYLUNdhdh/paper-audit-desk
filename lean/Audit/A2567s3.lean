import Mathlib

set_option autoImplicit false

namespace Audit.A2567s3

def NRset (a d k : ℕ) : Set ℕ :=
  { n | 0 < n ∧ ¬ ∃ c : Fin k → ℕ, ∑ j, c j * (a + (j : ℕ) * d) = n }

noncomputable def sMu (a d k μ : ℕ) : ℚ :=
  ∑' x : NRset a d k, ((x.1 : ℚ) ^ μ)

def claim_1 : Prop :=
  ∀ a d k μ : ℕ, 0 < a → 0 < d → 0 < k → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    sMu a d k μ =
      1 / ((μ : ℚ) + 1) *
        (∑ κ ∈ Finset.range (μ + 1),
          ∑ l ∈ Finset.range (μ + 1 - κ + 1),
            ∑ j ∈ Finset.range (l + 1),
              (Nat.choose (μ + 1) κ : ℚ) *
                (Nat.choose (μ + 1 - κ) l : ℚ) *
                (Nat.choose (l + 1) j : ℚ) *
                bernoulli κ * bernoulli j *
                ((a : ℚ) ^ ((μ : ℤ) - (l : ℤ))) * (d : ℚ) ^ l / ((l : ℚ) + 1) *
                (((Nat.cast ((a - 1) / (k - 1)) : ℚ) + 1) ^ (μ + 1 - κ - l) *
                    (a : ℚ) ^ (l + 1 - j) - 1 -
                  ∑ i ∈ Finset.Icc 1 ((a - 1) / (k - 1)),
                    (((i : ℚ) + 1) ^ (μ + 1 - κ - l) -
                      (i : ℚ) ^ (μ + 1 - κ - l)) *
                      ((Nat.cast (i * (k - 1) + 1) : ℚ) ^ (l + 1 - j)))) +
      bernoulli (μ + 1) / ((μ : ℚ) + 1) * ((a : ℚ) ^ (μ + 1) - 1)

end Audit.A2567s3
