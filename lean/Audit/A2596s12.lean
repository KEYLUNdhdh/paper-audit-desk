import Mathlib

set_option autoImplicit false

namespace Audit.A2596s12

def IsWeighingMatrixInt {n : ℕ} (k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingMatrixReal {n : ℕ} (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def UnbiasedPair {n : ℕ} (k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrixReal k
    (fun i j => (Real.sqrt (k : ℝ))⁻¹ * (((W1 * W2.transpose) i j : ℤ) : ℝ))

def rowToF3 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ZMod 3 :=
  fun j => ((W i j : ℤ) : ZMod 3)

def C3Code {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (rowToF3 W))

def InDualCode {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ZMod 3) : Prop :=
  ∀ y ∈ C3Code W, ∑ j : Fin n, x j * y j = 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ),
    IsWeighingMatrixInt k W1 →
    IsWeighingMatrixInt k W2 →
    UnbiasedPair k W1 W2 →
    k ≡ 0 [MOD 3] →
    ∀ i : Fin n, InDualCode W1 (rowToF3 W2 i)

end Audit.A2596s12
