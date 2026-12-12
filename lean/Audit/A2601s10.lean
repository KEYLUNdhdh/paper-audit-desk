import Mathlib

set_option autoImplicit false

namespace Audit.A2601s10

noncomputable def primeDivs (m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 m).filter fun p => Nat.Prime p ∧ p ∣ m

noncomputable def lcmFinset (t : Finset ℕ) : ℕ :=
  t.toList.foldl Nat.lcm 1

noncomputable def dOf (n : ℕ) : ℕ :=
  lcmFinset (Finset.Icc 1 n)

noncomputable def pOf (r : ℚ) (F : Finset ℚ) : ℕ :=
  2 * r.den *
    lcmFinset ((F.biUnion fun q => primeDivs q.den).image fun p => p - 1)

noncomputable def a1Pow (M : ℕ) (F : Finset ℚ) : ℚ :=
  ∏ q ∈ F, (q.den : ℚ) ^ M

noncomputable def a2Pow (M : ℕ) (F : Finset ℚ) : ℚ :=
  ∏ q ∈ F, ∏ p ∈ primeDivs q.den, (p : ℚ) ^ (M / (p - 1))

noncomputable def rFun (r : ℚ) (s n M : ℕ) (F : Finset ℚ) (t : ℚ) : ℚ :=
  (a1Pow M F * a2Pow M F *
      (Nat.factorial n : ℚ) ^ (s + 1) /
      (Nat.factorial (n / r.den) : ℚ) ^
        ((r.den + 2 * r.num.toNat) * F.card)) *
    ((t - r * (n : ℚ)) *
        (∏ q ∈ F, ∏ j ∈ Finset.range M,
          (t - r * (n : ℚ) + (j : ℚ) + q)) /
        (∏ j ∈ Finset.range (n + 1), (t + (j : ℚ)) ^ (s + 1)))

def claim_1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (r : ℚ) (s n i M Rn : ℕ) (B : ℝ) (F : Finset ℚ) (a : ℕ → ℕ → ℚ),
      0 < r →
      Odd s →
      0 < s →
      0 < B →
      K < (s : ℝ) →
      K < B →
      (s : ℝ) ≥ 10 * (2 * (r : ℝ) + 1) * B ^ 2 →
      (∀ q : ℚ, q ∈ F ↔
        ∃ x y : ℕ, (x : ℚ) / (y : ℚ) = q ∧
          (Nat.totient y : ℝ) ≤ B ∧ 1 ≤ x ∧ x ≤ y ∧ Nat.gcd x y = 1) →
      (F.card : ℝ) ≤ B ^ 2 →
      pOf r F ∣ n →
      0 < n →
      (M : ℚ) = (2 * r + 1) * (n : ℚ) →
      (Rn : ℚ) = r * (n : ℚ) →
      (∀ q ∈ F, ∀ p ∈ primeDivs q.den, (p - 1) ∣ M) →
      (∀ t : ℚ, (∀ j : ℕ, j ≤ n → t + (j : ℚ) ≠ 0) →
        (∑ i' ∈ Finset.Icc 1 s,
          ∑ k ∈ Finset.range (n + 1), a i' k / (t + (k : ℚ)) ^ i') =
          rFun r s n M F t) →
      Odd i →
      3 ≤ i →
      i ≤ s →
      ∃ z : ℤ,
        ((dOf n : ℚ) ^ (s + 1 - i)) *
          (∑ k ∈ Finset.range (n + 1), a i k) = (z : ℚ)

end Audit.A2601s10
