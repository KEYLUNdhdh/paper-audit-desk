import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s26

noncomputable def y2num (n k : ℕ) (lam : ℂ) : ℂ :=
  ((Nat.factorial (2 * k) : ℂ))⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) *
            (((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℂ)) ^ n *
            lam ^ (2 * (l : ℤ) - (j : ℤ))

noncomputable def eulerNegPoly (n l : ℕ) (x mu : ℂ) : ℂ :=
  ((2 : ℂ) ^ l)⁻¹ *
    ∑ j ∈ Finset.range (l + 1),
      (Nat.choose l j : ℂ) * mu ^ j * (x + (j : ℂ)) ^ n

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2num n k lam =
      ((-1 : ℂ) ^ n * (2 : ℂ) ^ (n + k) / (Nat.factorial (2 * k) : ℂ)) *
        ∑ l ∈ Finset.range (k + 1),
          (Nat.choose k l : ℂ) * lam ^ (-(l : ℤ)) *
            eulerNegPoly n l (-(l : ℂ) / 2) (lam ^ 2)

end Audit.A3064s26
