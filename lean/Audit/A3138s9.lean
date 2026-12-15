import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s9

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (D : ℕ), ∃ (C_D C' : ℝ), 0 < C_D ∧ 0 < C' ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (f : (Fin D → ℤ) → ℝ), (∀ x, 0 ≤ f x) →
    (∀ (x : Fin D → ℤ) (i : Fin D), f (Function.update x i (x i + (n : ℤ))) = f x) →
    ∀ (Ω : Set (Fin D → ℝ)), IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty →
    ∀ (r : ℝ), 0 < r → Metric.ball (0 : Fin D → ℝ) r ⊆ Ω → C_D * (n : ℝ) ≤ r →
    ∃ (S : Finset (Fin D → ℤ)) (hS : ∀ x, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ Ω) (hSne : S.Nonempty)
      (θ : ℝ), |θ| ≤ C' * ((n : ℝ) / r) ∧
      (∑ x ∈ S, f x) / (S.card : ℝ) =
        (1 + θ) * ((∑ y : Fin D → Fin n, f (fun i => ((y i : ℕ) : ℤ))) / ((n : ℝ) ^ D))

end Audit.A3138s9
