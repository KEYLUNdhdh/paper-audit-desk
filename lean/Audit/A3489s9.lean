import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s9

def claim_1 : Prop :=
  (∀ si a b : ℤ,
    (si = 1 ∨ si = -1) → (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    a * si + si * b = si * (a + b) ∧
    (a ≠ b → a * si + si * b = 0) ∧
    (a = b → a * si + si * b = 2 ∨ a * si + si * b = -2)) ∧
  (∀ fk ncanc : ℤ, 0 ≤ ncanc → ncanc ≤ fk → fk - 2 * ncanc ≤ fk) ∧
  (∀ fk ck u : ℤ,
    Even fk → Even ck → ck % 4 ≠ fk % 4 →
    u % 4 = fk % 4 → -fk ≤ u → u ≤ fk →
    max 2 (|ck| - fk) ≤ |ck + u|)

end Audit.A3489s9
