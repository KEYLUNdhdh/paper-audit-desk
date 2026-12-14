import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3374s36

def claim_1 : Prop :=
  ∀ (n m : ℕ) (k : ℝ) (c cb : ℕ) (lam : ℕ → ℝ),
    0 < k → cb ≤ n → c ≤ n → cb + c ≤ n → n - cb ≤ m →
    (∀ (i : ℕ), 1 ≤ i → i ≤ cb → lam i = -k) →
    (∀ (i : ℕ), cb < i → i ≤ n - c → -k < lam i ∧ lam i < k) →
    (∀ (i : ℕ), n - c < i → i ≤ n → lam i = k) →
    ∃ (lamNeg lamNegL lamU lamUL qLam : ℕ → ℝ)
      (energyNeg energyNegL energyQNeg energyU energyUL energyQU : ℝ),
      (∀ (i : ℕ), 1 ≤ i → i ≤ c → lamNeg i = -(2 * k - 2)) ∧
      (∀ (t : ℕ), cb < t → t ≤ n - c →
        lamNeg (c + (t - cb)) = 2 - k - lam t ∧
        -(2 * k - 2) < lamNeg (c + (t - cb)) ∧
        lamNeg (c + (t - cb)) < 2) ∧
      (∀ (i : ℕ), n - cb < i → i ≤ m → lamNeg i = 2) ∧
      (∀ (i : ℕ), 1 ≤ i → i ≤ c → lamNegL i = 4 * k - 4) ∧
      (∀ (t : ℕ), c < t → t ≤ n - cb →
        lamNegL t = 3 * k - 4 + lam t ∧
        4 * k - 4 > lamNegL t ∧ lamNegL t > 2 * k - 4) ∧
      (∀ (i : ℕ), n - cb < i → i ≤ m → lamNegL i = 2 * k - 4) ∧
      qLam = lamNegL ∧
      energyNeg = (∑ t ∈ Finset.Icc 1 (n - cb), |lam t + k - 2|) +
        2 * ((m : ℝ) - (n : ℝ) + (cb : ℝ)) ∧
      energyNegL = energyNeg ∧
      energyQNeg = energyNeg ∧
      (∀ (i : ℕ), 1 ≤ i → i ≤ c → lamU i = 2 * k - 2) ∧
      (∀ (t : ℕ), cb < t → t ≤ n - c → t < n - c →
        lamU (c + (t - cb)) = k - 2 + lam t ∧
        2 * k - 2 > lamU (c + (t - cb)) ∧
        lamU (c + (t - cb)) > -2) ∧
      (∀ (t : ℕ), cb < t → t ≤ n - c → t = n - c →
        lamU (c + (t - cb)) = 2 * k - 2 + lam t ∧
        lamU (c + (t - cb)) > -2) ∧
      (∀ (i : ℕ), n - cb < i → i ≤ m → lamU i = -2) ∧
      (∀ (i : ℕ), 1 ≤ i → i ≤ c → lamUL i = 0) ∧
      (∀ (t : ℕ), c < t → t ≤ n - cb →
        lamUL t = k - lam t ∧ 0 < lamUL t ∧ lamUL t < 2 * k) ∧
      (∀ (i : ℕ), n - cb < i → i ≤ m → lamUL i = 2 * k) ∧
      energyU = energyNeg ∧
      energyUL = energyNeg ∧
      energyQU = energyNeg

end Audit.A3374s36
