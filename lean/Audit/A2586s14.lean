import Mathlib

set_option autoImplicit false

namespace Audit.A2586s14

def IsWeighingMatrixInt {n : ℕ} (k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * Matrix.transpose W = (k : ℤ) • 1

def IsWeighingMatrixReal {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ M * Matrix.transpose M = (k : ℝ) • 1

def ToRealMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (W i j : ℝ)

def AreUnbiased {n : ℕ} (k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrixInt k W1 ∧ IsWeighingMatrixInt k W2 ∧
    IsWeighingMatrixReal k ((1 / Real.sqrt (k : ℝ)) • (ToRealMatrix W1 * Matrix.transpose (ToRealMatrix W2)))

def RowFp {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ZMod p :=
  fun j => ((W i j : ℤ) : ZMod p)

def DotFp {n : ℕ} (p : ℕ) (x y : Fin n → ZMod p) : ZMod p :=
  ∑ j, x j * y j

def CodeFp {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Submodule (ZMod p) (Fin n → ZMod p) :=
  Submodule.span (ZMod p) (Set.range fun i => RowFp p W i)

def InDualFp {n : ℕ} (p : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ZMod p) : Prop :=
  ∀ y, y ∈ CodeFp p W → DotFp p x y = 0

def claim_1 : Prop :=
  ∀ (n k p : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ),
    Nat.Prime p → 5 ≤ p →
    AreUnbiased k W1 W2 →
    k ≡ 0 [MOD p] →
    ∀ i, InDualFp p W1 (RowFp p W2 i)

end Audit.A2586s14
