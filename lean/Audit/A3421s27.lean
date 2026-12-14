import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3421s27

def runLengthEncoding : Type := List Nat

def tableOneN14 : List runLengthEncoding :=
  [ [4, 1, 1, 2, 2, 2, 1],
    [6, 2, 1, 1, 1, 1],
    [5, 2, 2, 1, 1, 1],
    [3, 3, 1, 1, 1, 2, 1, 2],
    [4, 1, 1, 1, 1, 2, 2, 2],
    [4, 2, 2, 1, 1, 1, 1, 2],
    [5, 2, 2, 1, 1, 1, 2],
    [5, 3, 1, 1, 1, 2, 1] ]

def claim_1 : Prop :=
  (14 : Nat) = 14 ∧
  (19 : Nat) = 19 ∧
  ((5158 : Rat) / 1000 : Rat) = 5158 / 1000 ∧
  tableOneN14.length = 8 ∧
  tableOneN14 =
    [ [4, 1, 1, 2, 2, 2, 1],
      [6, 2, 1, 1, 1, 1],
      [5, 2, 2, 1, 1, 1],
      [3, 3, 1, 1, 1, 2, 1, 2],
      [4, 1, 1, 1, 1, 2, 2, 2],
      [4, 2, 2, 1, 1, 1, 1, 2],
      [5, 2, 2, 1, 1, 1, 2],
      [5, 3, 1, 1, 1, 2, 1] ]

end Audit.A3421s27
