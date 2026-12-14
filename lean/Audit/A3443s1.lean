import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s1

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    (∃ p s : ℕ, p.Prime ∧ 0 < s ∧ Fintype.card K = p ^ s) →
    Odd (Fintype.card K) →
    ∀ (χ η : K → ℂ),
      (∀ x y : K, χ (x + y) = χ x * χ y) →
      (∃ x : K, χ x ≠ 1) →
      (∀ c : K, c ≠ 0 → ((∃ x : K, x * x = c) → η c = 1) ∧ ((¬ ∃ x : K, x * x = c) → η c = -1)) →
      ∀ a2 a1 a0 : K, a2 ≠ 0 →
        (∑ c : K, χ (a2 * c ^ 2 + a1 * c + a0)) =
          χ (a0 - a1 ^ 2 * (4 * a2)⁻¹) * η a2 *
            (∑ c ∈ Finset.univ.filter (fun c : K => c ≠ 0), η c * χ c)

end Audit.A3443s1
