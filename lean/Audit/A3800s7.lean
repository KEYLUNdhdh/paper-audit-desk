import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s7

def l2sq {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∑ i, y i ^ 2

def claim_1 : Prop :=
  ∀ (n d k : ℕ) (ε : ℝ) (v : Fin n → (Fin d → ℝ)),
    (0 < ε) →
    (24 * Real.log (n : ℝ) / ε ^ 2 ≤ (k : ℝ)) →
    (1 - 1 / (n : ℝ) ≤
      ∑ ω : Fin k → Fin d → Bool,
        (if (∀ i j : Fin n,
          (1 - ε) * l2sq (fun t => v i t - v j t) ≤
            l2sq (fun a => ∑ b, (if ω a b then (Real.sqrt (k : ℝ))⁻¹
              else -((Real.sqrt (k : ℝ))⁻¹)) * (v i b - v j b)) ∧
          l2sq (fun a => ∑ b, (if ω a b then (Real.sqrt (k : ℝ))⁻¹
              else -((Real.sqrt (k : ℝ))⁻¹)) * (v i b - v j b)) ≤
            (1 + ε) * l2sq (fun t => v i t - v j t))
        then (1 / 2 : ℝ) ^ (k * d) else 0))

end Audit.A3800s7
