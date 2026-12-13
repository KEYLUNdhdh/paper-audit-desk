import Mathlib

set_option autoImplicit false

namespace Audit.A2789s2

def claim_1 : Prop := ∀ φ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 ≤ φ t) → (∀ s t : ℝ, 0 < s → s ≤ t → φ s ≤ φ t) → (∀ t : ℝ, 0 < t → ∀ m : ℕ, 0 < m → (m : ℝ) * φ t ≤ φ ((m : ℝ) * t)) → Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (φ t / t)) Filter.atTop (nhds (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (φ t / t)))

end Audit.A2789s2
