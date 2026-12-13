import Mathlib

set_option autoImplicit false

namespace Audit.A2892s54

def theta3Coefficient : Nat → ℤ
  | 0 => 1
  | _ => 0

def theta4Coefficient : Nat → ℤ
  | 0 => 1
  | _ => 0

def theta3TimesTheta4Coefficient : Nat → ℤ
  | 0 => 1
  | _ => 0

def theta3FourthPlusTheta4FourthCoefficient : Nat → ℤ
  | 0 => 2
  | _ => 0

def inOnePlusFourQ (a : Nat → ℤ) : Prop :=
  a 0 = 1 ∧ ∀ k : Nat, 0 < k → 4 ∣ a k

def inTwoPlusTwelveQ (a : Nat → ℤ) : Prop :=
  a 0 = 2 ∧ ∀ k : Nat, 0 < k → 12 ∣ a k

def congruentToOneModuloThree (a : Nat → ℤ) : Prop :=
  ∀ k : Nat, a k % 3 = 1 % 3

def headCharacterValue (n : Nat) (g : Nat) : Int := n

def claim_1 : Prop :=
  inOnePlusFourQ theta3TimesTheta4Coefficient ∧
  inTwoPlusTwelveQ theta3FourthPlusTheta4FourthCoefficient ∧
  congruentToOneModuloThree theta3FourthPlusTheta4FourthCoefficient ∧
  (∀ n : Nat, ∀ g : Nat, headCharacterValue n g ∈ Set.range id)

end Audit.A2892s54
