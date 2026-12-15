import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s6

noncomputable def matchingKK (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), (((Nat.choose n l) ^ 2 * l.factorial : ℕ) : ℝ) * lam ^ l
noncomputable def betaF (lam : ℝ) (t : ℤ) : ℝ :=
  1 + (t : ℝ) * lam
noncomputable def Fd (lam : ℝ) (d : ℕ) (Lam : ℤ → ℝ) (aK : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * (lam * (1 - (d : ℝ) * aK) + Lam (t : ℤ) - Lam ((t : ℤ) - 1))
noncomputable def claim_1 : Prop :=
  ∀ (d t : ℕ) (lam : ℝ) (Lam : ℤ → ℝ) (aK : ℝ),
    2 ≤ d → 1 ≤ t → t ≤ d - 1 →
    aK = lam * matchingKK lam (d - 1) / matchingKK lam d →
    Lam ((d : ℤ) - 1) = 0 →
    Lam ((d : ℤ) - 2) = (1 / ((d : ℝ) - 1)) + lam -
      (aK / (((d : ℝ) - 1) * lam)) * betaF lam (d : ℤ) * betaF lam ((d : ℤ) - 1) →
    Fd lam d Lam aK t =
      ((t : ℝ) * ((d : ℝ) - 1) / matchingKK lam d) *
        ∑ l ∈ Finset.Icc (t - 1) (d - 2),
          (((d - 1 - t).factorial : ℝ) / ((l + 1 - t).factorial : ℝ)) * lam ^ (d - l) * matchingKK lam l

end Audit.A3234s6
