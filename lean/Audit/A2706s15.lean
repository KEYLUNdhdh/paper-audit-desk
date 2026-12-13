import Mathlib

set_option autoImplicit false

namespace Audit.A2706s15

def cyclotomicCoset (q n x : ℕ) : Set ℕ :=
  {y | ∃ i : ℕ, i < n ∧ y = (q ^ i * x) % (q ^ n - 1)}

def claim_1 : Prop :=
  ∀ (q n x : ℕ),
    Nat.Prime q →
    0 < n →
    x < q ^ n - 1 →
    (q * x) % (q ^ n - 1) ∈ cyclotomicCoset q n x

end Audit.A2706s15
