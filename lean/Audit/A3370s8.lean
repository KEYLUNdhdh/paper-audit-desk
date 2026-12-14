import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s8

def PnkVal (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin n → Fin n =>
    (∀ a, c (c a) = c a) ∧ (Finset.univ.image c).card = k ∧
    ∀ y ∈ Finset.univ.image c,
      2 ≤ (Finset.univ.filter (fun a => c a = y)).card)).card
noncomputable def phiGolden : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℝ), phiGolden ≤ lam →
    (PnkVal n k : ℝ) ≤ lam ^ n *
      ∏ j ∈ Finset.range (2 * k - 1), (((n : ℤ) - 1 - (j : ℤ) : ℤ) : ℝ)

end Audit.A3370s8
