import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s6

def RestrictedROC (conditional : Bool → Bool → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a : Bool, ∃ threshold : ℝ,
    p.1 = conditional false a threshold ∧
    p.2 = conditional true a threshold}

def ConditionalKolmogorov
    (conditional : Bool → Bool → ℝ → ℝ)
    (conditional' : Bool → Bool → ℝ → ℝ) : ℝ :=
  let differences a y threshold :=
    |conditional a y threshold - conditional' a y threshold|
  max
    (max
      (max (differences false false 0) (differences false false 1))
      (max (differences false true 0) (differences false true 1)))
    (max
      (max (differences true false 0) (differences true false 1))
      (max (differences true true 0) (differences true true 1)))

def claim_1 : Prop :=
  ∀ (conditional conditional' : Bool → Bool → ℝ → ℝ)
    (p : ℝ × ℝ),
    p ∈ RestrictedROC conditional →
      ∃ q : ℝ × ℝ,
        q ∈ RestrictedROC conditional' ∧
        ‖p - q‖ ≤ Real.sqrt 2 *
          ConditionalKolmogorov conditional conditional'

end Audit.A3504s6
