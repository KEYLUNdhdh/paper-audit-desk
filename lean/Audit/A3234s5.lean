import Mathlib

set_option autoImplicit false

namespace Audit.A3234s5

open Classical
def betaR (t : ℕ) (lam : ℝ) : ℝ := 1 + (t : ℝ) * lam
def betaZ (s : ℤ) (lam : ℝ) : ℝ := 1 + (s : ℝ) * lam
def Mval (i j k : ℕ) (lam : ℝ) : ℝ :=
  1 + ((i : ℝ) + (j : ℝ) + 2 * (k : ℝ)) * lam +
    ((k : ℝ) ^ 2 + (k : ℝ) * ((i : ℝ) + (j : ℝ) - 1) + (i : ℝ) * (j : ℝ)) * lam ^ 2
noncomputable def gammae (d i j k t : ℕ) (lam : ℝ) : ℝ :=
  (1 / (lam + Mval i j k lam)) *
    ((if t = 0 then lam else 0) +
     (if t = 1 then ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
       (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) then betaR j lam else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then (k : ℝ) * lam else 0))
noncomputable def gammaf (d i j k t : ℕ) (lam : ℝ) : ℝ :=
  (1 / (((d : ℝ) - 1) * (lam + Mval i j k lam))) *
    ((if t = 0 then ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
       (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam) else 0) +
     (if t = 1 then (((d : ℝ) - 1) * lam + ((d : ℝ) - 2) *
       ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
        (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam)) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 2 then (((i : ℝ) + (k : ℝ) - 1) * (k : ℝ) * lam) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then
       (((d : ℝ) - (i : ℝ) - (k : ℝ)) * (k : ℝ) * lam + ((i : ℝ) + (k : ℝ)) * (j : ℝ) * lam) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) then
       (((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) * (j : ℝ) * lam + ((i : ℝ) + (k : ℝ))) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) + 1 then ((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) else 0))
def claim_1 : Prop :=
  ∀ (d i j k t : ℕ) (lam : ℝ), 0 < d → i < d → j < d → k < d →
    gammae d i j k t lam =
      (1 / (lam + Mval i j k lam)) *
        ((if t = 0 then lam else 0) +
         (if t = 1 then ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
           (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) then betaR j lam else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then (k : ℝ) * lam else 0)) ∧
    gammaf d i j k t lam =
      (1 / (((d : ℝ) - 1) * (lam + Mval i j k lam))) *
        ((if t = 0 then ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
           (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam) else 0) +
         (if t = 1 then (((d : ℝ) - 1) * lam + ((d : ℝ) - 2) *
           ((i : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ)) lam +
            (k : ℝ) * lam * betaZ ((j : ℤ) + (k : ℤ) - 1) lam)) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 2 then (((i : ℝ) + (k : ℝ) - 1) * (k : ℝ) * lam) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then
           (((d : ℝ) - (i : ℝ) - (k : ℝ)) * (k : ℝ) * lam + ((i : ℝ) + (k : ℝ)) * (j : ℝ) * lam) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) then
           (((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) * (j : ℝ) * lam + ((i : ℝ) + (k : ℝ))) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) + 1 then ((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) else 0))

end Audit.A3234s5
