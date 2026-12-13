import Mathlib

set_option autoImplicit false

namespace Audit.A2599s13

def claim_1 : Prop :=
  (∀ (K : Type) [RCLike K] (w : ℕ → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (a A : K) (x y : ℕ → K),
      Summable (fun i => w i * ‖x i‖ ^ 2) →
      Summable (fun i => w i * ‖y i‖ ^ 2) →
      (0 ≤ ∑' i, w i * RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i)))) →
      (0 ≤ (∑' i, w i * ‖x i‖ ^ 2) * (∑' i, w i * ‖y i‖ ^ 2) - ‖∑' i, algebraMap ℝ K (w i) * x i * star (y i)‖ ^ 2 ∧
       (∑' i, w i * ‖x i‖ ^ 2) * (∑' i, w i * ‖y i‖ ^ 2) - ‖∑' i, algebraMap ℝ K (w i) * x i * star (y i)‖ ^ 2 ≤ 1 / 4 * ‖A - a‖ ^ 2 * (∑' i, w i * ‖y i‖ ^ 2) ^ 2)) ∧
  (∀ C : ℝ,
    (∀ (K : Type) [RCLike K] (w : ℕ → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (a A : K) (x y : ℕ → K),
        Summable (fun i => w i * ‖x i‖ ^ 2) →
        Summable (fun i => w i * ‖y i‖ ^ 2) →
        (0 ≤ ∑' i, w i * RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i)))) →
        (∑' i, w i * ‖x i‖ ^ 2) * (∑' i, w i * ‖y i‖ ^ 2) - ‖∑' i, algebraMap ℝ K (w i) * x i * star (y i)‖ ^ 2 ≤ C * ‖A - a‖ ^ 2 * (∑' i, w i * ‖y i‖ ^ 2) ^ 2) →
    1 / 4 ≤ C)

end Audit.A2599s13
