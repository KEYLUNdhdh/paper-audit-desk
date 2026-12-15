import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s2

def trackTotal (n l : ℕ) : ℕ := ((n-2)+(l-3)-1)/(l-3)

def lastSize (n l : ℕ) : ℕ := (n-2) % (l-3)

def trackNode (n l i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ trackTotal n l ∧ 1 ≤ j ∧ j ≤ l-3 ∧
    (i < trackTotal n l ∨ lastSize n l = 0 ∨ j ≤ lastSize n l)

def claim_1 : Prop := ∀ n l : ℕ, 7 ≤ l → 2*l ≤ n-1 →
  ∀ i k j : ℕ, 1 ≤ i → i ≤ trackTotal n l → 1 ≤ k → k ≤ trackTotal n l → i ≠ k →
    lastSize n l + 1 ≤ j → j ≤ l-3 → trackNode n l i j ∧ trackNode n l k j

end Audit.A1983s2
