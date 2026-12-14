import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s68

def tensorOf {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun i j k l => if i = k ∧ j = l then A i j else 0
def symm4 {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k l, S i j k l = S j i k l ∧ S i j k l = S i k j l ∧
    S i j k l = S i j l k ∧ S i j k l = S k j i l ∧ S i j k l = S i l k j ∧
    S i j k l = S l k j i ∧ S i j k l = S k i j l ∧ S i j k l = S j k l i
def nonnegDef4 {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * x i * x j * x k * x l
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ, (∀ i j, A i j = A j i) →
    let S := tensorOf A
    (∀ i j k l, S i j k l = if i = k ∧ j = l then A i j else 0) ∧
    symm4 S ∧
    (nonnegDef4 S ↔ ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, A i j * (x i) ^ 2 * (x j) ^ 2)

end Audit.A3816s68
