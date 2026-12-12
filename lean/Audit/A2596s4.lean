import Mathlib

set_option autoImplicit false

namespace Audit.A2596s4

def IsWeighingMatrixInt (n k : Nat) (W : Matrix (Fin n) (Fin n) Int) : Prop :=
  (forall i j, W i j = 0 \/ W i j = 1 \/ W i j = -1) /\
    W * W.transpose = (k : Int) • (1 : Matrix (Fin n) (Fin n) Int)
def IsWeighingMatrixReal (n k : Nat) (W : Matrix (Fin n) (Fin n) Real) : Prop :=
  (forall i j, W i j = 0 \/ W i j = 1 \/ W i j = -1) /\
    W * W.transpose = (k : Real) • (1 : Matrix (Fin n) (Fin n) Real)
def AreUnbiasedWeighingMatrices (n k : Nat) (W1 W2 : Matrix (Fin n) (Fin n) Int) : Prop :=
  IsWeighingMatrixInt n k W1 /\ IsWeighingMatrixInt n k W2 /\
    IsWeighingMatrixReal n k
      (((Real.sqrt (k : Real))⁻¹) •
        ((W1.map fun x : Int => (x : Real)) *
          (W2.map fun x : Int => (x : Real)).transpose))
def IsLatinSquare (t : Nat) (L : Fin t -> Fin t -> Fin t) : Prop :=
  (forall i a, ExistsUnique fun j => L i j = a) /\
    (forall j a, ExistsUnique fun i => L i j = a)
def AreSuitableLatinSquares (t : Nat) (L1 L2 : Fin t -> Fin t -> Fin t) : Prop :=
  forall i1 i2, ExistsUnique fun j => L1 i1 j = L2 i2 j
def claim_1 : Prop :=
  forall n k t f : Nat,
    (Exists fun W : Matrix (Fin n) (Fin n) Int => IsWeighingMatrixInt n k W) ->
    (Exists fun L : Fin f -> (Fin t -> Fin t -> Fin t) =>
      Function.Injective L /\
        (forall i, IsLatinSquare t (L i)) /\
        (forall i j, i ≠ j -> AreSuitableLatinSquares t (L i) (L j))) ->
    n ≤ t ->
    Exists fun Wfam : Fin f -> Matrix (Fin (t * n)) (Fin (t * n)) Int =>
      Function.Injective Wfam /\
        (forall i, IsWeighingMatrixInt (t * n) (k ^ 2) (Wfam i)) /\
        (forall i j, i ≠ j ->
          AreUnbiasedWeighingMatrices (t * n) (k ^ 2) (Wfam i) (Wfam j))

end Audit.A2596s4
