import Mathlib

set_option autoImplicit false

namespace Audit.A2908s20

noncomputable def y2num (n k : ℕ) (lam : ℂ) : ℂ :=
  (Nat.factorial (2 * k) : ℂ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) *
            (((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℂ) ^ n) *
            lam ^ (2 * (l : ℤ) - (j : ℤ))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam t : ℂ), 0 < k →
    deriv (fun _ : ℂ => y2num n k lam) t =
      lam * y2num n k lam -
        lam / ((k : ℂ) * (2 * (k : ℂ) - 1)) * y2num n (k - 1) lam

end Audit.A2908s20
