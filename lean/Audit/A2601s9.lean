import Mathlib

set_option autoImplicit false

namespace Audit.A2601s9

noncomputable def Fpoly (r : ℚ) (n a b : ℕ) : Polynomial ℚ :=
  Polynomial.C
    ((∏ p ∈ Nat.primeFactors b, (p : ℚ) ^ ⌊(2 * r + 1) * (n : ℚ) / ((p : ℚ) - 1)⌋₊)
      / ((Nat.factorial (n / r.den) : ℚ) ^ ⌊(r.den : ℚ) * (2 * r + 1)⌋₊)
      * (b : ℚ) ^ ⌊(2 * r + 1) * (n : ℚ)⌋₊)
  * ∏ j ∈ Finset.range ⌊(2 * r + 1) * (n : ℚ)⌋₊,
      (Polynomial.X - Polynomial.C (r * (n : ℚ)) + Polynomial.C (j : ℚ)
        + Polynomial.C ((a : ℚ) / (b : ℚ)))

noncomputable def Ftilde (r : ℚ) (n a b : ℕ) : Polynomial ℚ :=
  if (a : ℚ) / (b : ℚ) = 1 then
    (Polynomial.X - Polynomial.C (r * (n : ℚ))) * Fpoly r n 1 1
  else
    Fpoly r n a b

def dNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (dNat n) (n + 1)

def claim_1 : Prop :=
  ∀ (r : ℚ) (B : ℝ) (s n a b ℓ k : ℕ),
    0 < r →
    0 < B →
    0 < s →
    Odd s →
    10 * (2 * (r : ℝ) + 1) * B ^ 2 ≤ (s : ℝ) →
    0 < n →
    (Nat.totient b : ℝ) ≤ B →
    1 ≤ a →
    a ≤ b →
    Nat.gcd a b = 1 →
    r.den ∣ n →
    (∃ m : ℕ, (m : ℚ) = r * (n : ℚ)) →
    (∃ m : ℕ, (m : ℚ) = (2 * r + 1) * (n : ℚ)) →
    (∀ p : ℕ, p.Prime → p ∣ b → ∃ m : ℕ, (m : ℚ) = (2 * r + 1) * (n : ℚ) / ((p : ℚ) - 1)) →
    ∃ z : ℤ, (z : ℚ) = ((dNat n ^ ℓ : ℕ) : ℚ)
      * ((Ftilde r n a b).comp (Polynomial.X - Polynomial.C (k : ℚ))).coeff ℓ

end Audit.A2601s9
