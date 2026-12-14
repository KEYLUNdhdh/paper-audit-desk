import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s6

def optimalSet (S : Set ℝ) (c : ℝ) : Set ℝ :=
  {w ∈ S | ∀ v ∈ S, c * v ≥ c * w}

def risk (loss : ℝ → ℝ) (x : ℝ) : ℝ := loss x

def minimizes (r : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ y, r x ≤ r y

def claim_1 : Prop :=
  ∀ (S : Set ℝ) (loss : ℝ → ℝ) (m c : ℝ),
    (minimizes (risk loss) c → optimalSet S c ⊆ optimalSet S m) ∧
    (∃! w, w ∈ optimalSet S c → optimalSet S c ⊆ optimalSet S m)

end Audit.A3540s6
