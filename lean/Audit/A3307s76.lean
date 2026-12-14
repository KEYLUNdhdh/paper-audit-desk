import Mathlib

set_option autoImplicit false

namespace Audit.A3307s76

def folnerSeqN5 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪
      (Φ N \ (Φ N).image (fun x => x + m))).card /
      (Φ N).card)
    Filter.atTop (nhds 0)

noncomputable def besSeminorm5 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup
    (fun N => (((Φ N).card : ℝ)⁻¹) *
      ∑ n ∈ Φ N, ‖f n‖ ^ 2)
    Filter.atTop)

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, folnerSeqN5 Φ →
    ¬ ∀ f : ℕ → ℂ, besSeminorm5 Φ f = 0 → f = 0

end Audit.A3307s76
