import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s18

def PauliOp (n : Nat) : Type := (Fin n → ZMod 2) × (Fin n → ZMod 2) × ZMod 4
def liftZMod2 (a : ZMod 2) : ZMod 4 := (ZMod.val a : ZMod 4)
def mulOp (n : Nat) (a b : PauliOp n) : PauliOp n :=
  (a.1 + b.1, a.2.1 + b.2.1,
    a.2.2 + b.2.2 + 2 * ∑ j : Fin n, liftZMod2 (a.2.1 j) * liftZMod2 (b.1 j))
def negOp (n : Nat) (a : PauliOp n) : PauliOp n :=
  (a.1, a.2.1, a.2.2 + 2)
def claim_1 : Prop :=
  ∀ n : Nat, ∀ a b : PauliOp n,
    (mulOp n a b = mulOp n b a ∨ mulOp n a b = negOp n (mulOp n b a)) ∧
    mulOp n a a = (0, 0, 0)

end Audit.A3818s18
