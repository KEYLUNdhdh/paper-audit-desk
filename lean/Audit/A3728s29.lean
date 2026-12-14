import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s29

def claim_1 : Prop :=
  ∀ (d N : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L Lm μ γ B : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (wk wkt e : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ k, 0 ≤ p k) →
    (∑ k, p k) = 1 →
    (∀ k x, HasFDerivAt (F k) (innerSL ℝ (g k x)) x) →
    0 < Lm →
    (∀ k x y, ‖g k x - g k y‖ ≤ L * ‖x - y‖) →
    (∀ k x y, -Lm * ‖x - y‖ ^ 2 ≤ inner ℝ (g k x - g k y) (x - y)) →
    0 < μ - Lm →
    0 ≤ γ → γ ≤ 1 →
    1 ≤ B →
    (∀ k, e k = g k (wk k) + μ • (wk k - w)) →
    (∀ k, ‖e k‖ ≤ γ * ‖g k w‖) →
    (∀ k, ‖wk k - wkt k‖ ≤ (1 + γ) / (μ - Lm) * ‖g k w‖) →
    ‖∑ k, p k • g k w‖ ≠ 0 →
    (∑ k, p k * ‖g k w‖ ^ 2) ≤ B ^ 2 * ‖∑ k, p k • g k w‖ ^ 2 →
    ‖∑ k, p k • (g k (wk k) - g k (wkt k) - e k)‖ ≤
      ∑ k, p k * (L * ‖wk k - wkt k‖ + ‖e k‖) ∧
    (∑ k, p k * (L * ‖wk k - wkt k‖ + ‖e k‖)) ≤
      (L * (1 + γ) / (μ - Lm) + γ) * (∑ k, p k * ‖g k w‖) ∧
    (L * (1 + γ) / (μ - Lm) + γ) * (∑ k, p k * ‖g k w‖) ≤
      (L * (1 + γ) / (μ - Lm) + γ) * B * ‖∑ k, p k • g k w‖

end Audit.A3728s29
