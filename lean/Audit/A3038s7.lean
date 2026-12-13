import Mathlib

set_option autoImplicit false

namespace Audit.A3038s7

noncomputable def Fsum (D : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊D⌋₊ + 1)).filter Nat.Prime, (1 / (p : ℝ))

noncomputable def SrND (N D : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.range ⌈N⌉₊).filter (fun n : ℕ => 0 < n ∧ (n : ℝ) < N ∧ Squarefree n ∧
    n.primeFactors.card = r ∧ ∀ p ∈ n.primeFactors, ¬ ((p : ℝ) < D))

noncomputable def SrkND (N D B₁ : ℝ) (r k : ℕ) : Finset ℕ :=
  (SrND N D r).filter (fun n : ℕ =>
    (n.primeFactors.filter (fun p : ℕ =>
      (p : ℝ) < Real.exp (Real.sqrt (Real.log N * Real.exp (Fsum D - B₁))))).card = k)

noncomputable def BadUnion (N D B₁ : ℝ) (r : ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)).filter
    (fun k : ℕ => |(r : ℝ) - 0.5 * (k : ℝ)| > Real.rpow (r : ℝ) (2 / 3 : ℝ))).biUnion
    (fun k : ℕ => SrkND N D B₁ r k)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N D B₁ : ℝ) (r : ℕ),
      Real.log (Real.log N) > (1 + ε) * Real.log (Real.log D) →
      0 < (1 + ε) * Real.log (Real.log D) →
      0 < r →
      (1 : ℝ) ≤ ε * (r : ℝ) →
      ε * (r : ℝ) ≤ Real.log (Real.log N / Real.exp (Fsum D - B₁)) →
      Real.log (Real.log N / Real.exp (Fsum D - B₁)) ≤ ε⁻¹ * (r : ℝ) →
      ((BadUnion N D B₁ r).card : ℝ) / ((SrND N D r).card : ℝ) ≤
        C * Real.exp (-c * Real.rpow (Real.log (Real.log N)) (1 / 3 : ℝ))

end Audit.A3038s7
