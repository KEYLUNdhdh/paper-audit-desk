import Mathlib

set_option autoImplicit false

namespace Audit.A2586s11

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
  W * W.transpose = (k : ℤ) • 1

def IsWeighingMatrixReal (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, M i j = 1 ∨ M i j = -1 ∨ M i j = 0) ∧
  M * M.transpose = (k : ℝ) • 1

def IsUnbiased (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrix n k W1 ∧ IsWeighingMatrix n k W2 ∧
  IsWeighingMatrixReal n k
    ((Real.sqrt (k : ℝ))⁻¹ •
      ((W1.map (fun x : ℤ => (x : ℝ))) *
        (W2.map (fun x : ℤ => (x : ℝ))).transpose))

def ExistsMutuallyUnbiasedWeighingMatrices (f n k : ℕ) : Prop :=
  ∃ s : Finset (Matrix (Fin n) (Fin n) ℤ),
    s.card = f ∧
    (∀ W ∈ s, IsWeighingMatrix n k W) ∧
    (∀ W1 ∈ s, ∀ W2 ∈ s, W1 ≠ W2 → IsUnbiased n k W1 W2)

def claim_1 : Prop :=
  ∀ f n k : ℕ, 0 < n → 0 < k → 2 ≤ f →
    ExistsMutuallyUnbiasedWeighingMatrices f n k →
    ((f : ℝ) ≤ ((n : ℝ) - 1) * ((n : ℝ) + 4) / 6 ∧
      (3 * (k : ℝ) - ((n : ℝ) + 2) > 0 →
        (f : ℝ) ≤ (k : ℝ) * ((n : ℝ) - 1) / (3 * (k : ℝ) - ((n : ℝ) + 2))))

end Audit.A2586s11
