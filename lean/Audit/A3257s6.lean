import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s6

def Comp (n : Nat) : Type := { l : List Nat // (∀ a ∈ l, 0 < a) ∧ l.sum = n }
def desList : List Nat -> List Nat
  | [] => []
  | [_] => []
  | x :: xs => x :: (desList xs).map (fun y => y + x)
def compLe (x y : List Nat) : Prop := ∀ d ∈ desList y, d ∈ desList x
def claim_1 : Prop := ∀ (n k : Nat), 0 ≤ k -> k < n -> ∀ (q : ℚ) (C : Comp n -> ℚ) (s : Nat -> Nat -> ℚ), s n k = (-q) ^ (n - k - 1) * tsum (fun α : Comp n => if n - k ≤ α.1.headD 0 then C α else 0)

end Audit.A3257s6
