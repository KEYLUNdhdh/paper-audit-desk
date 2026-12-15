import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s5

noncomputable def betaF (lam : ℝ) (t : ℤ) : ℝ :=
  1 + (t : ℝ) * lam
noncomputable def Mijk (lam : ℝ) (i j k : ℕ) : ℝ :=
  1 + ((i : ℝ) + (j : ℝ) + 2 * (k : ℝ)) * lam +
    ((k : ℝ) ^ 2 + (k : ℝ) * ((i : ℝ) + (j : ℝ) - 1) + (i : ℝ) * (j : ℝ)) * lam ^ 2
noncomputable def gammaE (lam : ℝ) (i j k t : ℕ) : ℝ :=
  (1 / (lam + Mijk lam i j k)) *
    ((if t = 0 then lam else 0) +
     (if t = 1 then (i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) then betaF lam (j : ℤ) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then (k : ℝ) * lam else 0))
noncomputable def gammaF (lam : ℝ) (d i j k t : ℕ) : ℝ :=
  (1 / (((d : ℝ) - 1) * (lam + Mijk lam i j k))) *
    ((if t = 0 then (i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1) else 0) +
     (if t = 1 then ((d : ℝ) - 1) * lam + ((d : ℝ) - 2) * ((i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1)) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 2 then ((i : ℝ) + (k : ℝ) - 1) * (k : ℝ) * lam else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then ((d : ℝ) - (i : ℝ) - (k : ℝ)) * (k : ℝ) * lam + ((i : ℝ) + (k : ℝ)) * (j : ℝ) * lam else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) then ((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) * (j : ℝ) * lam + ((i : ℝ) + (k : ℝ)) else 0) +
     (if (t : ℤ) = (i : ℤ) + (k : ℤ) + 1 then (d : ℝ) - 1 - (i : ℝ) - (k : ℝ) else 0))
noncomputable def claim_1 : Prop :=
  ∀ (d i j k t : ℕ) (lam : ℝ),
    i ≤ d - 1 → j ≤ d - 1 → k ≤ d - 1 →
    gammaE lam i j k t =
      (1 / (lam + Mijk lam i j k)) *
        ((if t = 0 then lam else 0) +
         (if t = 1 then (i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) then betaF lam (j : ℤ) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then (k : ℝ) * lam else 0)) ∧
    gammaF lam d i j k t =
      (1 / (((d : ℝ) - 1) * (lam + Mijk lam i j k))) *
        ((if t = 0 then (i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1) else 0) +
         (if t = 1 then ((d : ℝ) - 1) * lam + ((d : ℝ) - 2) * ((i : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ)) + (k : ℝ) * lam * betaF lam ((j : ℤ) + (k : ℤ) - 1)) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 2 then ((i : ℝ) + (k : ℝ) - 1) * (k : ℝ) * lam else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) - 1 then ((d : ℝ) - (i : ℝ) - (k : ℝ)) * (k : ℝ) * lam + ((i : ℝ) + (k : ℝ)) * (j : ℝ) * lam else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) then ((d : ℝ) - 1 - (i : ℝ) - (k : ℝ)) * (j : ℝ) * lam + ((i : ℝ) + (k : ℝ)) else 0) +
         (if (t : ℤ) = (i : ℤ) + (k : ℤ) + 1 then (d : ℝ) - 1 - (i : ℝ) - (k : ℝ) else 0))

end Audit.A3234s5
