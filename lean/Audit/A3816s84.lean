import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s84

open Finset
def symmQ7 {n : ℕ} (S : Fin n → Fin n → Fin n → ℚ) : Prop :=
  ∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧
    S i j k = S k i j ∧ S i j k = S k j i
def SR {n : ℕ} (S : Fin n → Fin n → Fin n → ℚ) : Fin n → Fin n → Fin n → ℝ :=
  fun i j k => ((S i j k : ℚ) : ℝ)
def l2eig {n : ℕ} (S : Fin n → Fin n → Fin n → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, S i j k * x i * x j) = lam * x k
def l3eig {n : ℕ} (S : Fin n → Fin n → Fin n → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, S i j k * x i * x j) = lam * (x k) ^ 2
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ S : Fin n → Fin n → Fin n → ℚ, symmQ7 S →
    ∀ d a b : ℚ, ∀ lam : ℝ,
      lam = ((a : ℚ) : ℝ) + ((b : ℚ) : ℝ) * Real.sqrt ((d : ℚ) : ℝ) →
      (∃ x : Fin n → ℝ, x ≠ 0 ∧ (l2eig (SR S) lam x ∨ l3eig (SR S) lam x)) ↔
      (∃ x : Fin n → ℝ, x ≠ 0 ∧ l2eig (SR S) lam x) ∨
      (∃ x : Fin n → ℝ, x ≠ 0 ∧ l3eig (SR S) lam x)

end Audit.A3816s84
