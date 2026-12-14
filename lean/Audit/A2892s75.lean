import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s75

def quadEvalZ (a b g x y : ℤ) : ℤ := a * x ^ 2 + b * x * y + g * y ^ 2
def Qmem (C D : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧ 0 < t.2.2.1 ∧ t.2.1 ^ 2 - 4 * t.1 * t.2.2.1 = D ∧
    Int.gcd t.2.2.2.1 t.2.2.2.2 = 1 ∧
    quadEvalZ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = C
def Qset (C D : ℤ) : Set (ℤ × ℤ × ℤ × ℤ × ℤ) := {t | Qmem C D t}
def Qnmem (n C D : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ (a b g r s : ℤ), t = (n * a, b, g, r, n * s) ∧
    0 < n * a ∧ 0 < g ∧ b ^ 2 - 4 * (n * a) * g = D ∧
    Int.gcd r (n * s) = 1 ∧ quadEvalZ (n * a) b g r (n * s) = n * C
def Qnset (n C D : ℤ) : Set (ℤ × ℤ × ℤ × ℤ × ℤ) := {t | Qnmem n C D t}
def claim_1 : Prop :=
  ∀ (n C D : ℤ), 0 < C → D < 0 → 1 ≤ n → Qset C D = Qnset n C D

end Audit.A2892s75
