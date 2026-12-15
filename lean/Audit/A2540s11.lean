import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2540s11

noncomputable def epsilonK (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ k * (Nat.factorial (k + 4) : ℝ))

noncomputable def deltaProd (m : ℕ) (h : ℕ → ℤ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (i + 1) m, (h i - h j).natAbs

noncomputable def tauPairSum (m : ℕ) (τ : ℤ → ℝ) (h : ℕ → ℤ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc (i + 1) m, τ (h i - h j)

noncomputable def nzBox (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ≠ 0)

noncomputable def tauMoment (τ : ℤ → ℝ) (q : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ nzBox N, (τ n) ^ q) / ((nzBox N).card : ℝ)

def claim_1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (m : ℕ), 1 ≤ m →
  ∃ (τ : ℤ → ℝ),
    (∀ n : ℤ, 0 ≤ τ n) ∧
    (∀ n : ℤ, n ≠ 0 → 1 ≤ τ n) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ), N.Prime →
      ∀ (j : ℕ) (h : ℕ → ℤ),
        (∀ i ∈ Finset.Icc 1 j,
          epsilonK k * (N : ℝ) ≤ (h i : ℝ) ∧ (h i : ℝ) ≤ 2 * epsilonK k * (N : ℝ)) →
        (∀ i₁ ∈ Finset.Icc 1 j, ∀ i₂ ∈ Finset.Icc 1 j, i₁ ≠ i₂ → h i₁ ≠ h i₂) →
        (∏ p ∈ (deltaProd m h).primeFactors,
          (1 + C * (p : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ tauPairSum m τ h) ∧
    (∀ q : ℝ, 0 < q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), N.Prime → tauMoment τ q N ≤ C)

end Audit.A2540s11
