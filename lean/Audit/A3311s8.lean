import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s8

def stepSet : Set (ℤ × ℤ) :=
  {(-1, 0), (0, 1), (1, 0), (1, -1), (0, -1)}

def chi (x y : ℚ) : ℚ :=
  if x = 0 ∨ y = 0 then 0 else 1 / x + 1 / y + x + y + x / y

def chiX (x y : ℚ) : ℚ :=
  if x = 0 ∨ y = 0 then 0 else -1 / x ^ 2 + 1 + 1 / y

def chiY (x y : ℚ) : ℚ :=
  if x = 0 ∨ y = 0 then 0 else -1 / y ^ 2 + 1 - x / y ^ 2

def numeratorX (x y : ℚ) : ℚ :=
  x ^ 2 + x ^ 2 * y - y

def numeratorY (x y : ℚ) : ℚ :=
  y ^ 2 - x - 1

def claim_1 : Prop :=
  ∀ x y : ℚ, x ≠ 0 → y ≠ 0 →
    chi x y = 1 / x + 1 / y + x + y + x / y ∧
    x ^ 2 * y * chiX x y = numeratorX x y ∧
    numeratorX x y = x ^ 2 + x ^ 2 * y - y ∧
    y ^ 2 * chiY x y = numeratorY x y ∧
    numeratorY x y = y ^ 2 - x - 1

end Audit.A3311s8
