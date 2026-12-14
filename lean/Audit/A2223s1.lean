import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2223s1

structure Digraph where
  V : Type
  arc : V → V → Bool

def modifiedCycleFive : Digraph where
  V := Fin 5
  arc u v :=
    (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 0)

def hermitianAdjacencyModifiedCycleFive :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun u v =>
    if u = v then 0
    else if modifiedCycleFive.arc u v = true ∧ modifiedCycleFive.arc v u = true then 1
    else if modifiedCycleFive.arc u v = true then Complex.I
    else if modifiedCycleFive.arc v u = true then -Complex.I
    else 0

def claim_1 : Prop :=
  (Polynomial.C (-1 : ℂ) ^ 5 *
      Matrix.charpoly hermitianAdjacencyModifiedCycleFive =
        Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2) ∧
    ∃ v : Fin 5 → ℂ,
      v ≠ 0 ∧
      Matrix.mulVec hermitianAdjacencyModifiedCycleFive v = 2 • v

end Audit.A2223s1
