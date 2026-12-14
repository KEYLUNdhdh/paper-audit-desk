import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s4

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G] (p : ℕ),
    Nat.Prime p →
    (p ∣ Fintype.card G) ↔ (p ∣ (Monoid.exponent G : ℕ))

end Audit.A3458s4
