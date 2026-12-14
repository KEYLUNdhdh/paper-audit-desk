import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s2

def flr (n l : ℤ) : ℤ := (n - 2) / (l - 3)

def cel (n l : ℤ) : ℤ := (n - 2 + (l - 4)) / (l - 3)

def tval (n l : ℤ) : ℤ := cel n l

def sval (n l : ℤ) : ℤ := n - flr n l * (l - 3) - 2

def secondLayer (n l : ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  { e | ∃ i1 i2 j : ℤ, 1 ≤ i1 ∧ i1 ≠ i2 ∧ i2 ≤ tval n l ∧ i1 ≤ tval n l ∧ sval n l + 1 ≤ j ∧ j ≤ l - 3 ∧ e = ((i1, j), (i2, j)) }

def claim_1 : Prop :=
  ∀ n l : ℤ, 0 < n → 0 < l → 7 ≤ l → 2 * l ≤ n - 1 →
    ∀ i1 i2 j : ℤ, 1 ≤ i1 → i1 ≠ i2 → i2 ≤ tval n l → i1 ≤ tval n l →
      sval n l + 1 ≤ j → j ≤ l - 3 → ((i1, j), (i2, j)) ∈ secondLayer n l

end Audit.A1983s2
