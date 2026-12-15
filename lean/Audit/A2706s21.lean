import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s21

structure VectorExponentModel where
  m : Nat
  V : Type
  zero : V
  add : V → V → V
  alpha : V
  pow : ZMod m → V
  pow_zero : pow 0 = zero
  pow_add : ∀ i j : ZMod m, pow (i + j) = add (pow i) (pow j)
  isSubspace : Set V → Prop

def pairSubspace {m : Nat} {V : Type}
    (zero : V) (add : V → V → V)
    (pow : ZMod m → V) (a i : ZMod m) : Set V :=
  {zero, pow i, pow (a + i), add (pow i) (pow (a + i))}

def claim_1 : Prop :=
  ∀ (n k : Nat) (M : VectorExponentModel),
    M.m = 2 ^ n - 1 ∧
    n ≥ 2 ∧ k ≥ 2 ∧ Nat.Coprime k n →
    ∀ (a i : ZMod M.m),
      pairSubspace M.zero M.add M.pow a i =
        {M.zero, M.pow i, M.pow (a + i),
          M.add (M.pow i) (M.pow (a + i))} ∧
      M.isSubspace
        (pairSubspace M.zero M.add M.pow a i)

end Audit.A2706s21
