import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s23

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : N ≠ 0) (d : ℕ)
    (p : Fin N → ℝ)
    (hp : ∀ k, 0 ≤ p k)
    (hps : ∑ k : Fin N, p k = 1)
    (F : Fin N → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ w, f w = ∑ k : Fin N, p k * F k w)
    (hF : ∀ k, Differentiable ℝ (F k))
    (hfD : Differentiable ℝ f)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (B_epsilon : ℝ)
    (hB : ∀ w, ‖fderiv ℝ f w‖ ^ 2 > epsilon →
      Real.sqrt ((∑ k : Fin N, p k * ‖fderiv ℝ (F k) w‖ ^ 2) / ‖fderiv ℝ f w‖ ^ 2) ≤ B_epsilon)
    (w : EuclideanSpace ℝ (Fin d))
    (hw : ‖fderiv ℝ f w‖ ^ 2 > epsilon),
    ∑ k : Fin N, p k * ‖fderiv ℝ (F k) w - fderiv ℝ f w‖ ^ 2 ≥ B_epsilon

end Audit.A3728s23
