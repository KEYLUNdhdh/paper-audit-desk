import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s41

def claim_1 : Prop :=
  ∀ s n k : ℕ,
    ∀ f a : Finset (Fin (s + 1)) → ℕ,
    (∀ S : Finset (Fin (s + 1)), 2 ≤ S.card → f S ≤ a S) →
    (∀ i : Fin (s + 1), a {i} = Nat.choose (n - s - 1) (k - 1)) →
    ((∑ i : Fin (s + 1), f {i}) + f ∅ ≤ s * Nat.choose (n - s - 1) (k - 1)) →
    (∑ S : Finset (Fin (s + 1)), f S) ≤ ∑ S : Finset (Fin (s + 1)), a S

end Audit.A3526s41
