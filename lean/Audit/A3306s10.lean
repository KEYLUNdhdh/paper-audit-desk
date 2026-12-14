import Mathlib

set_option autoImplicit false

namespace Audit.A3306s10

def claim_1 : Prop :=
  ∀ (p m n r : ℕ) (md nd : ℕ → ℕ),
    Nat.Prime p →
    (∀ i : ℕ, i ≤ r → md i < p) →
    (∀ i : ℕ, i ≤ r → nd i < p) →
    (∑ i ∈ Finset.range (r + 1), md i * p ^ i) = m →
    (∑ i ∈ Finset.range (r + 1), nd i * p ^ i) = n →
    (Nat.choose m n : ZMod p) =
      ∏ i ∈ Finset.range (r + 1), (Nat.choose (md i) (nd i) : ZMod p)

end Audit.A3306s10
