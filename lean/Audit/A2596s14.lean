import Mathlib

set_option autoImplicit false

namespace Audit.A2596s14

def IsWeighingMatrixInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
    W * Matrix.transpose W = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingMatrixReal (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = -1 ∨ A i j = 0) ∧
    A * Matrix.transpose A = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def IsUnbiasedWeighing (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrixReal n k
    (fun i j => (Real.sqrt (k : ℝ))⁻¹ * (((W1 * Matrix.transpose W2) i j : ℤ) : ℝ))

def RowOverZModP (p n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Fin n → ZMod p :=
  fun j => ((W i j : ℤ) : ZMod p)

def IsDualCodeword (p n : ℕ) (W1 : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ZMod p) : Prop :=
  ∀ y ∈ Submodule.span (ZMod p) (Set.range (RowOverZModP p n W1)),
    Finset.sum Finset.univ (fun j => x j * y j) = 0

def claim_1 : Prop :=
  ∀ (n p k : ℕ), Nat.Prime p → 5 ≤ p →
    ∀ (W1 W2 : Matrix (Fin n) (Fin n) ℤ),
      IsWeighingMatrixInt n k W1 →
      IsWeighingMatrixInt n k W2 →
      IsUnbiasedWeighing n k W1 W2 →
      k ≡ 0 [MOD p] →
      ∀ i : Fin n, IsDualCodeword p n W1 (RowOverZModP p n W2 i)

end Audit.A2596s14
