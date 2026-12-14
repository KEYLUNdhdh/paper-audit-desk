import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s16

open Matrix
def IsHadamardPrinted {n : Nat} (H : Matrix (Fin n) (Fin n) Int) : Prop :=
  (forall a b, H a b = 1 ∨ H a b = -1) ∧ H * H.transpose = 1 ∧ H.transpose * H = 1
def IsSymmetricMat {n : Nat} (H : Matrix (Fin n) (Fin n) Int) : Prop :=
  H.transpose = H
def HasConstantDiagonal {n : Nat} (H : Matrix (Fin n) (Fin n) Int) : Prop :=
  exists c : Int, forall a, H a a = c
def IsCoverParameters (n : Nat) (r : Int) (c : Int) : Prop :=
  True
def DeltaOf (n : Nat) (r : Int) (c : Int) : Int :=
  (n : Int) - r * c - 2
def claim_1 : Prop :=
  forall (n : Nat) (c : Int) (B : Matrix (Fin n) (Fin n) Int),
    DeltaOf n 2 c = -2 →
    (forall a, B a a = 0) →
    (forall a b, a ≠ b → B a b = 1 ∨ B a b = -1) →
    (IsHadamardPrinted (B + 1) ∧ IsSymmetricMat (B + 1) ∧ HasConstantDiagonal (B + 1)) ∧
    (forall H : Matrix (Fin n) (Fin n) Int,
      IsHadamardPrinted H → IsSymmetricMat H → HasConstantDiagonal H →
      exists c2 : Int, IsCoverParameters n 2 c2 ∧ 2 * c2 = (n : Int))

end Audit.A3528s16
