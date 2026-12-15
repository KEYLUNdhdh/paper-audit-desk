import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s8

def Comp (n : Nat) : Type := { l : List Nat // (∀ a ∈ l, 0 < a) ∧ l.sum = n }
def desList : List Nat -> List Nat
  | [] => []
  | [_] => []
  | x :: xs => x :: (desList xs).map (fun y => y + x)
def compLe (x y : List Nat) : Prop := ∀ d ∈ desList y, d ∈ desList x
def claim_1 : Prop := ∀ (n k : Nat), 0 ≤ k -> k < n -> ∀ (C : Comp n -> ℚ) (E : Nat -> Nat -> ℚ), E n k = tsum (fun α : Comp n => if α.1.length = k then C α else 0)

end Audit.A3257s8
