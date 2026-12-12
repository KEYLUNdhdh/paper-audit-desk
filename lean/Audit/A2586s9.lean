import Mathlib

set_option autoImplicit false

namespace Audit.A2586s9

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧ W * Matrix.transpose W = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiasedWeighingMatrices (n k : ℕ) (W V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k W ∧ IsWeighingMatrix n k V ∧ IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W * Matrix.transpose V))

def InnerVal (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

def InnerValues (n : ℕ) (X : Set (Fin n → ℝ)) : Set ℝ :=
  {r | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ InnerVal n x y = r}

def IsOrthonormalBasisSet (n : ℕ) (s : Set (Fin n → ℝ)) : Prop :=
  ∃ b : Fin n → (Fin n → ℝ), (∀ i, InnerVal n (b i) (b i) = 1) ∧ (∀ i j, i ≠ j → InnerVal n (b i) (b j) = 0) ∧ s = Set.range b

def claim_1 : Prop :=
  ∀ f n k : ℕ, 0 < f → 0 < n → 0 < k → 2 ≤ f →
    ((∃ S : Finset (Matrix (Fin n) (Fin n) ℝ), S.card = f ∧ (∀ W ∈ S, IsWeighingMatrix n k W) ∧ (∀ W ∈ S, ∀ V ∈ S, W ≠ V → AreUnbiasedWeighingMatrices n k W V)) ↔
     (∃ X : Set (Fin n → ℝ), (∀ x ∈ X, InnerVal n x x = 1) ∧ InnerValues n X = {1 / Real.sqrt (k : ℝ), -(1 / Real.sqrt (k : ℝ)), 0} ∧ ∃ Xi : Fin (f + 1) → Set (Fin n → ℝ), (∀ i, IsOrthonormalBasisSet n (Xi i)) ∧ (∀ i j, i ≠ j → Disjoint (Xi i) (Xi j)) ∧ X = Set.iUnion Xi))

end Audit.A2586s9
