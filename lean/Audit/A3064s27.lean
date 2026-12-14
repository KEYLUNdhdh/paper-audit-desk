import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s27

noncomputable def y1Def (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (Nat.factorial k : ℂ)) * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def ENeg1Def (l : ℕ) (lam : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j ∈ Finset.range 2, (Nat.choose 1 j : ℂ) * (j : ℂ) ^ l * lam ^ j
def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 2 ≤ k →
    y1Def (n + 2) k lam = (k : ℂ) * y1Def n k lam + y1Def n (k - 2) lam - y1Def n (k - 1) lam +
      2 * (k : ℂ) * ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * ENeg1Def l lam * y1Def (n - l) k lam

end Audit.A3064s27
