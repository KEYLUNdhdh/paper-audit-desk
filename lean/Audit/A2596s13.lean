import Mathlib

set_option autoImplicit false

namespace Audit.A2596s13

def IsWeighingInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * Matrix.transpose W = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingReal (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * Matrix.transpose W = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def UnbiasedWeighing (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingInt n k W1 ∧ IsWeighingInt n k W2 ∧
    IsWeighingReal n k
      (((Real.sqrt (k : ℝ))⁻¹) •
        ((W1.map fun a : ℤ => (a : ℝ)) *
          Matrix.transpose (W2.map fun a : ℤ => (a : ℝ))))

def ternaryCode (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) :
    Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3)
    (Set.range fun i => fun j => ((W i j : ℤ) : ZMod 3))

def inner3 (n : ℕ) (x y : Fin n → ZMod 3) : ZMod 3 :=
  Finset.sum Finset.univ (fun i => x i * y i)

def InDualCode (n : ℕ) (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (x : Fin n → ZMod 3) : Prop :=
  ∀ y, y ∈ C → inner3 n x y = 0

def IsSelfOrthogonal (n : ℕ) (C : Submodule (ZMod 3) (Fin n → ZMod 3)) : Prop :=
  ∀ x, x ∈ C → InDualCode n C x

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ),
    IsWeighingInt n k W1 →
    IsWeighingInt n k W2 →
    UnbiasedWeighing n k W1 W2 →
    k ≡ 0 [MOD 3] →
    ((∀ x, x ∈ ternaryCode n W2 → InDualCode n (ternaryCode n W1) x) ∧
      ((∀ i j, (((W1 * Matrix.transpose W1) i j : ℤ) : ZMod 3) = 0) ∧
       (∀ i j, (((W2 * Matrix.transpose W2) i j : ℤ) : ZMod 3) = 0) ∧
       IsSelfOrthogonal n (ternaryCode n W1) ∧
       IsSelfOrthogonal n (ternaryCode n W2)))

end Audit.A2596s13
