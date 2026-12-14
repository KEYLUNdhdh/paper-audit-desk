import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3525s15

def IsSymmProg {G : Type*} [AddCommGroup G] (r : ℕ) (P : Finset G) : Prop :=
  ∃ M : Fin r → ℤ, ∃ v : Fin r → G,
    (∀ j, 1 ≤ M j) ∧ (∀ j, v j ≠ 0) ∧
    ∀ x : G, x ∈ P ↔ ∃ m : Fin r → ℤ,
      (∀ j, (-(M j : ℝ) / 2 < (m j : ℝ) ∧ (m j : ℝ) < (M j : ℝ) / 2)) ∧
      x = ∑ j, (m j) • v j
def IsSymmProperProg {G : Type*} [AddCommGroup G] (r : ℕ) (P : Finset G) : Prop :=
  ∃ M : Fin r → ℤ, ∃ v : Fin r → G,
    (∀ j, 1 ≤ M j) ∧ (∀ j, v j ≠ 0) ∧
    (∀ m m' : Fin r → ℤ,
      (∀ j, (-(M j : ℝ) / 2 < (m j : ℝ) ∧ (m j : ℝ) < (M j : ℝ) / 2)) →
      (∀ j, (-(M j : ℝ) / 2 < (m' j : ℝ) ∧ (m' j : ℝ) < (M j : ℝ) / 2)) →
      (∑ j, (m j) • v j) = (∑ j, (m' j) • v j) → m = m') ∧
    ∀ x : G, x ∈ P ↔ ∃ m : Fin r → ℤ,
      (∀ j, (-(M j : ℝ) / 2 < (m j : ℝ) ∧ (m j : ℝ) < (M j : ℝ) / 2)) ∧
      x = ∑ j, (m j) • v j
def claim_1 : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧ ∀ (d : ℕ) (G : Type*) [AddCommGroup G] (P : Finset G),
    1 ≤ d → IsSymmProg d P →
    (∀ x : G, x ≠ 0 → (d : ℝ) ^ (C0 * (d : ℝ) ^ 3) * (P.card : ℝ) ≤ (addOrderOf x : ℝ)) →
    ∃ Q : Finset G, ∃ r : ℕ, r ≤ d ∧ IsSymmProperProg r Q ∧
      (∀ x : G, x ∈ P → x ∈ Q) ∧
      (Q.card : ℝ) ≤ (d : ℝ) ^ (C0 * (d : ℝ) ^ 3) * (P.card : ℝ)

end Audit.A3525s15
