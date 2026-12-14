import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s19

def claim_1 : Prop :=
  ∀ (p m : ℕ) (ε : ℤ),
    Nat.Prime p → p % 2 = 1 → m > 0 → m % 2 = 0 →
    ε = 1 ∨ ε = -1 →
    let h := (m - 2) / 2
    let n : ℤ := (↑(p ^ (m - 1)) - 1) / ↑(p - 1) + ε * ↑(p ^ h)
    let A0 : ℤ := 1
    let A1 : ℤ := ↑(p ^ (m - 1)) + ε * ↑(p - 1) * ↑(p ^ h) - 1
    let A2 : ℤ := ↑(p - 1) * (↑(p ^ (m - 1)) - ε * ↑(p ^ h))
    let w1 : ℤ := ↑(p ^ (m - 2))
    let w2 : ℤ := ↑(p ^ (m - 2)) + ε * ↑(p ^ h)
    A0 + A1 + A2 = ↑(p ^ m) ∧
    w1 > 0 ∧ w2 > 0 ∧
    A1 > 0 ∧ A2 > 0 ∧
    n > 0 ∧
    (↑(p - 1) : ℤ) ∣ (↑(p ^ (m - 1)) - 1)

end Audit.A3140s19
