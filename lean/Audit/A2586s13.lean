import Mathlib

set_option autoImplicit false

namespace Audit.A2586s13

def EntryInt (a : ℤ) : Prop :=
  a = -1 ∨ a = 0 ∨ a = 1

def IsWeighingInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, EntryInt (W i j)) ∧
    W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

noncomputable def scaledProd (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (k : ℝ))⁻¹ •
    ((W1 * W2.transpose).map (fun a => (a : ℝ)))

def IsUnbiasedWeighing (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, scaledProd n k W1 W2 i j = -1 ∨
    scaledProd n k W1 W2 i j = 0 ∨ scaledProd n k W1 W2 i j = 1) ∧
    scaledProd n k W1 W2 * (scaledProd n k W1 W2).transpose =
      (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def rowVec3 (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Fin n → ZMod 3 :=
  fun j => (W i j : ZMod 3)

def C3code (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) :
    Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (rowVec3 n W))

def dot3 (n : ℕ) (x y : Fin n → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i

def dualSet3 (n : ℕ) (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Set (Fin n → ZMod 3) :=
  {x | ∀ y, y ∈ C → dot3 n x y = 0}

def selfOrthogonal3 (n : ℕ) (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Prop :=
  (C : Set (Fin n → ZMod 3)) ⊆ dualSet3 n C

def congruentZeroMat (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j ≡ 0 [ZMOD 3]

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ),
    IsWeighingInt n k W1 →
    IsWeighingInt n k W2 →
    IsUnbiasedWeighing n k W1 W2 →
    k ≡ 0 [MOD 3] →
    (((C3code n W2) : Set (Fin n → ZMod 3)) ⊆ dualSet3 n (C3code n W1)) ∧
    (congruentZeroMat n (W1 * W1.transpose) ∧
      congruentZeroMat n (W2 * W2.transpose)) ∧
    (selfOrthogonal3 n (C3code n W1) ∧ selfOrthogonal3 n (C3code n W2))

end Audit.A2586s13
