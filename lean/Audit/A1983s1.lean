import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s1

def offCycle (m i j : ℕ) : Prop :=
  i ≠ j ∧ i % m + 1 ≠ j ∧ j % m + 1 ≠ i

def claim_1 : Prop := ∀ m : ℕ, 3 ≤ m →
  ∀ a b c : ℕ, 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m → 1 ≤ c → c ≤ m →
    a ≠ b → a ≠ c → b ≠ c → a % 3 = b % 3 → c % 3 ≠ a % 3 →
    offCycle m c a ∨ offCycle m c b

end Audit.A1983s1
