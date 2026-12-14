import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s44

def claim_1 : Prop :=
  ∀ (k r ell : Nat) (s t : Nat → Nat),
    1 < r → r ∣ k →
    (∑ i ∈ Finset.Icc 1 ell, t i) = k - 1 →
    (∑ i ∈ Finset.Icc 1 ell, s i) = (∑ i ∈ Finset.Icc 1 ell, t i) + ell - 1 →
    (∑ i ∈ Finset.Icc 1 ell, s i) = k + k / r - 2 →
    (∀ i, 1 ≤ i → i ≤ ell → t i ≤ r) →
    ell = k / r ∧ (∃ j, 1 ≤ j ∧ j ≤ ell ∧ t j = r - 1 ∧ (∀ i, 1 ≤ i → i ≤ ell → i ≠ j → t i = r))

end Audit.A3759s44
