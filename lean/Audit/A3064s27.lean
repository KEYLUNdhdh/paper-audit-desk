import Mathlib

set_option autoImplicit false

namespace Audit.A3064s27

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def eneg1 (l : ℕ) (lam : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * y1 l 1 lam
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 2 ≤ k →
    y1 (n + 2) k lam = (k : ℂ) * y1 n k lam + y1 n (k - 2) lam - y1 n (k - 1) lam +
      2 * (k : ℂ) * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * eneg1 l lam * y1 (n - l) k lam

end Audit.A3064s27
