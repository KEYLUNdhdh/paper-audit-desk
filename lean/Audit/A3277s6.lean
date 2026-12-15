import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s6

def digit (M n a : Nat) (i : Fin n) : Nat :=
  (a / M ^ i.val) % M

def allowedA (M n : Nat) : Finset Nat :=
  (Finset.range (M ^ n)).filter fun a =>
    ∀ i : Fin n, digit M n a i ∈ ({0, 1, 3} : Finset Nat)

def allowedB (M n : Nat) : Finset Nat :=
  allowedA M n

def allowedC (M n : Nat) : Finset Nat :=
  (Finset.range (M ^ n)).filter fun c =>
    ∀ i : Fin n, digit M n c i ∈ ({1, 3, 4} : Finset Nat)

def constructedG (M n : Nat) : Finset (Nat × Nat) :=
  ((allowedA M n).product (allowedB M n)).filter fun p =>
    ∀ i : Fin n, digit M n p.1 i ≠ digit M n p.2 i

def sumSet (M n : Nat) : Finset Nat :=
  (constructedG M n).image fun p => p.1 + p.2

def differences (M n : Nat) : Finset Int :=
  (constructedG M n).image fun p => (p.1 : Int) - p.2

def claim_1 : Prop :=
  ∀ n M : Nat, 0 < n → 7 ≤ M →
    let A := allowedA M n
    let B := allowedB M n
    let C := sumSet M n
    let G := constructedG M n
    let N := 3 ^ n
    A = B ∧
    A.card ≤ N ∧
    B.card ≤ N ∧
    C.card ≤ N ∧
    A.card = N ∧
    B.card = N ∧
    C.card = N ∧
    C = allowedC M n ∧
    G.card = 6 ^ n ∧
    (differences M n).card = 6 ^ n

end Audit.A3277s6
