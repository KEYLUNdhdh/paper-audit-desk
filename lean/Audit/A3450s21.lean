import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s21

def MultilinearForm (m : ℕ) (κ : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (a : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) (s : ℝ),
    κ (Function.update x i (x i + s * a i)) = κ x + s * κ a

def IsProbWeights (n : ℕ) (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧ (∑ i : Fin n, p i) = 1

def claim_1 : Prop :=
  ∀ (m n : ℕ) (κ : (Fin m → ℝ) → ℝ),
    MultilinearForm m κ →
    ∀ (p : Fin n → ℝ), IsProbWeights n p →
      ∀ (g : Fin m → Fin n → ℝ) (f : Fin m → ℝ),
        (∀ i : Fin m, f i = ∑ j : Fin n, p j * g i j) →
        κ f = ∑ j : Fin n, p j * κ (fun i => g i j)

end Audit.A3450s21
