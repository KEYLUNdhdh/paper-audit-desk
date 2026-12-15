import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s84

def symmTensorQ {n : ℕ} (S : Fin n → Fin n → Fin n → ℚ) : Prop :=
  ∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧
    S i j k = S k i j ∧ S i j k = S k j i

def l2eig {n : ℕ} (S : Fin n → Fin n → Fin n → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, S i j k * x i * x j) = lam * x k

def l3eig {n : ℕ} (S : Fin n → Fin n → Fin n → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, S i j k * x i * x j) = lam * x k ^ 2

def inQuadField {d : ℚ} (lam : ℝ) : Prop :=
  ∃ a b : ℚ, lam = (a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)

def isSymmetricEigenvalue {n : ℕ} (S : Fin n → Fin n → Fin n → ℝ)
    (lam : ℝ) : Prop :=
  (∃ x : Fin n → ℝ, x ≠ 0 ∧ l2eig S lam x) ∨
    (∃ x : Fin n → ℝ, x ≠ 0 ∧ l3eig S lam x)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Fin n → Fin n → Fin n → ℚ, symmTensorQ S →
    ∀ d : ℚ, ∀ lam : ℝ, inQuadField (d := d) lam →
      (isSymmetricEigenvalue (fun i j k => (S i j k : ℝ)) lam ↔
        ((∃ x : Fin n → ℝ, x ≠ 0 ∧
          l2eig (fun i j k => (S i j k : ℝ)) lam x) ∨
          (∃ x : Fin n → ℝ, x ≠ 0 ∧
            l3eig (fun i j k => (S i j k : ℝ)) lam x)))

end Audit.A3816s84
