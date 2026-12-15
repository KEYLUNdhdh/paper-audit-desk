import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s10

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  ((Nat.factorial k : ℂ))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j)
noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  ((Nat.factorial (2 * k) : ℂ))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) * ∑ l ∈ Finset.range (j + 1), ((Nat.choose j l : ℂ) * (2 * (l : ℂ) - (j : ℂ)) ^ n * lam ^ (2 * (l : ℤ) - (j : ℤ))))
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    y2 n k lam = ((Nat.factorial k : ℂ) / (Nat.factorial (2 * k) : ℂ)) *
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) * y1 l j lam * y1 (n - l) (k - j) (lam⁻¹))

end Audit.A3064s10
