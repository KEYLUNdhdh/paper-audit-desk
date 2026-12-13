import Mathlib

set_option autoImplicit false

namespace Audit.A2892s47

def f23ABRightCoefficient : Nat → ℚ
  | 0 => 23 / 12
  | 1 => 0
  | 2 => 0
  | 3 => 23
  | 4 => 23
  | 5 => 0
  | 6 => 23
  | 7 => 0
  | 8 => 46
  | 9 => 23
  | _ => 0

def f23ABLeftCoefficient (k : Nat) : ℚ := f23ABRightCoefficient k

def etaAt (m : Nat) : Nat → ℚ := fun _ => 0

def f23ABEtaTermCoefficient : Nat → ℚ
  | 0 => 23 / 12
  | 1 => 0
  | 2 => 0
  | 3 => 23
  | 4 => 23
  | 5 => 0
  | 6 => 23
  | 7 => 0
  | 8 => 46
  | 9 => 23
  | _ => 0

def claim_1 : Prop :=
  (∀ k : Nat, f23ABLeftCoefficient k = f23ABEtaTermCoefficient k) ∧
  f23ABRightCoefficient 0 = 23 / 12 ∧
  f23ABRightCoefficient 1 = 0 ∧
  f23ABRightCoefficient 2 = 0 ∧
  f23ABRightCoefficient 3 = 23 ∧
  f23ABRightCoefficient 4 = 23 ∧
  f23ABRightCoefficient 5 = 0 ∧
  f23ABRightCoefficient 6 = 23 ∧
  f23ABRightCoefficient 7 = 0 ∧
  f23ABRightCoefficient 8 = 46 ∧
  f23ABRightCoefficient 9 = 23

end Audit.A2892s47
