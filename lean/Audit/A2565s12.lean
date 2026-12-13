import Mathlib

set_option autoImplicit false

namespace Audit.A2565s12

def SumEq (cubeTime conquerTime sumTime : ℚ) : Prop := cubeTime + conquerTime = sumTime
def claim_1 : Prop :=
  ((104302 : Nat) = 104302 ∧ SumEq 152.98 75.50 228.48 ∧ SumEq 608.46 174.94 783.40 ∧ SumEq 263.23 150.71 413.94 ∧ SumEq 789.43 263.79 1053.22 ∧ (1372.87 : ℚ) = 1372.87) ∧
  ((268551 : Nat) = 268551 ∧ SumEq 74.03 33.83 107.86 ∧ SumEq 92.09 48.82 140.91 ∧ SumEq 98.93 55.83 154.76 ∧ SumEq 487.45 220.27 707.72 ∧ (150.06 : ℚ) = 150.06) ∧
  ((934589 : Nat) = 934589 ∧ SumEq 136.94 74.44 211.38 ∧ SumEq 206.28 121.99 328.27 ∧ SumEq 156.78 107.16 263.94 ∧ SumEq 529.21 235.70 764.91 ∧ (631.91 : ℚ) = 631.91) ∧
  ((950025 : Nat) = 950025 ∧ SumEq 143.69 74.09 217.78 ∧ SumEq 152.49 99.67 252.16 ∧ SumEq 203.18 138.09 341.27 ∧ SumEq 550.47 226.99 777.46 ∧ (330.61 : ℚ) = 330.61) ∧
  ((980757 : Nat) = 980757 ∧ SumEq 112.22 30.41 142.63 ∧ SumEq 170.34 53.90 224.24 ∧ SumEq 181.14 60.53 241.67 ∧ SumEq 685.04 160.93 845.97 ∧ (155.57 : ℚ) = 155.57)

end Audit.A2565s12
