import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s22

noncomputable def gen5 {K : Type} [Field K] (ξ : K) (e j : ℕ) : Polynomial K :=
  (Polynomial.X ^ 4 - Polynomial.C (ξ ^ e)) ^ j
noncomputable def gen6 {K : Type} [Field K] (ξ : K) (e j0 j1 : ℕ) : Polynomial K :=
  (Polynomial.X ^ 2 - Polynomial.C (ξ ^ e)) ^ j0 * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ e)) ^ j1
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 25 →
  ∀ ξ : K, orderOf ξ = 24 →
    (∀ j : ℕ, j ≤ 5 →
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 1 → k = 3 → a = ξ ^ 4 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 5 j).natDegree = 4 * j ∧ gen5 ξ 5 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 5 → k = 3 → a = ξ ^ 23 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 5 j).natDegree = 4 * j ∧ gen5 ξ 5 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 9 → k = 3 → a = ξ ^ 6 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 21 j).natDegree = 4 * j ∧ gen5 ξ 21 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 13 → k = 3 → a = ξ →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 14 j).natDegree = 4 * j ∧ gen5 ξ 14 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 17 → k = 3 → a = ξ ^ 2 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 13 j).natDegree = 4 * j ∧ gen5 ξ 13 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 21 → k = 3 → a = ξ ^ 3 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 9 j).natDegree = 4 * j ∧ gen5 ξ 9 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 3 → k = 1 → a = 1 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 15 j).natDegree = 4 * j ∧ gen5 ξ 15 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 7 → k = 1 → a = ξ →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 11 j).natDegree = 4 * j ∧ gen5 ξ 11 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 11 → k = 1 → a = ξ ^ 2 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 7 j).natDegree = 4 * j ∧ gen5 ξ 7 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 15 → k = 1 → a = ξ ^ 3 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 3 j).natDegree = 4 * j ∧ gen5 ξ 3 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 19 → k = 1 → a = ξ ^ 4 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 23 j).natDegree = 4 * j ∧ gen5 ξ 23 j ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 23 → k = 1 → a = ξ ^ 5 →
        a ^ 20 * lam = ξ ^ (3 * k) ∧ (gen5 ξ 19 j).natDegree = 4 * j ∧ gen5 ξ 19 j ≠ 0)) ∧
    (∀ j0 j1 : ℕ, j0 ≤ 5 → j1 ≤ 5 →
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 2 → k = 1 → a = ξ ^ 23 →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 5 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 5 j0 j1 ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 6 → k = 1 → a = ξ ^ 6 →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 15 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 15 j0 j1 ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 10 → k = 1 → a = ξ →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 1 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 1 j0 j1 ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 14 → k = 1 → a = ξ ^ 2 →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 23 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 23 j0 j1 ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 18 → k = 1 → a = ξ ^ 3 →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 18 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 18 j0 j1 ≠ 0) ∧
      (∀ lam a : K, ∀ k : ℕ, lam = ξ ^ 22 → k = 1 → a = ξ ^ 4 →
        a ^ 20 * lam = ξ ^ (6 * k) ∧ (gen6 ξ 11 j0 j1).natDegree = 2 * j0 + 2 * j1 ∧ gen6 ξ 11 j0 j1 ≠ 0))

end Audit.A3537s22
