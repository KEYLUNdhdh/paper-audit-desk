import Mathlib

set_option autoImplicit false

namespace Audit.A2892s75

def Quad5 := ℤ × ℤ × ℤ × ℤ × ℤ
def Qset (C D : ℤ) : Set Quad5 :=
  { q | 0 < q.1 ∧ 0 < q.2.2.1 ∧ q.2.1 * q.2.1 - 4 * q.1 * q.2.2.1 = D ∧
    Int.gcd q.2.2.2.1 q.2.2.2.2 = 1 ∧
    q.1 * q.2.2.2.1 * q.2.2.2.1 + q.2.1 * q.2.2.2.1 * q.2.2.2.2 + q.2.2.1 * q.2.2.2.2 * q.2.2.2.2 = C }
def Qnset (n C D : ℤ) : Set Quad5 :=
  { q | ∃ α β γ r s : ℤ, q = (n * α, β, γ, r, n * s) ∧ 0 < n * α ∧ 0 < γ ∧
    β * β - 4 * (n * α) * γ = D ∧ Int.gcd r (n * s) = 1 ∧
    (n * α) * r * r + β * r * (n * s) + γ * (n * s) * (n * s) = n * C }
def claim_1 : Prop :=
  ∀ n C D : ℤ, 1 ≤ n → 0 < C → D < 0 → Qset C D = Qnset n C D

end Audit.A2892s75
