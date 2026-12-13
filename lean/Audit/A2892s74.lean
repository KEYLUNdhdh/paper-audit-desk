import Mathlib

set_option autoImplicit false

namespace Audit.A2892s74

def Quad5 := ℤ × ℤ × ℤ × ℤ × ℤ
def MemQ (C D : ℤ) (q : Quad5) : Prop :=
  0 < q.1 ∧ 0 < q.2.2.2 ∧ q.2.1 * q.2.1 - 4 * q.1 * q.2.2.1 = D ∧
  Int.gcd q.2.2.2.1 q.2.2.2.2 = 1 ∧
  q.1 * q.2.2.2.1 * q.2.2.2.1 + q.2.1 * q.2.2.2.1 * q.2.2.2.2 + q.2.2.1 * q.2.2.2.2 * q.2.2.2.2 = C
def RelQ (q q' : Quad5) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = 1 ∧
    q' = (q.1 * a * a + q.2.1 * a * c + q.2.2.1 * c * c,
      2 * q.1 * a * b + q.2.1 * (a * d + b * c) + 2 * q.2.2.1 * c * d,
      q.1 * b * b + q.2.1 * b * d + q.2.2.1 * d * d,
      d * q.2.2.2.1 - b * q.2.2.2.2,
      -c * q.2.2.2.1 + a * q.2.2.2.2)
def OrbitCD (C D : ℤ) := { s : Set Quad5 // ∃ q : Quad5, MemQ C D q ∧ s = { q' : Quad5 | MemQ C D q' ∧ RelQ q q' } }
def claim_1 : Prop :=
  ∀ C D : ℤ, 0 < C → D < 0 →
    Nonempty ({ m : ℤ // 0 ≤ m ∧ m < 2 * C ∧ m * m ≡ 1 [ZMOD 4 * C] } ≃ OrbitCD C D)

end Audit.A2892s74
