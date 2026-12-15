import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s27

noncomputable def fallingFactorial (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def genBinom (x : ℝ) (k : ℕ) : ℝ :=
  fallingFactorial x k / (k.factorial : ℝ)
noncomputable def Rone (q p k : ℕ) : ℝ :=
  -(-1 : ℝ) ^ (k / p) * genBinom ((q : ℝ) / (p : ℝ) - 1) (k / p)
noncomputable def Rtwo (q p k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), Rone q p j
def residueMod (p k : ℕ) : ℕ :=
  k % p
def claim_1 : Prop :=
  ∀ (p q k : ℕ), 0 < p →
    Rtwo q p k =
      -(p : ℝ) * (-1 : ℝ) ^ (k / p) * genBinom ((q : ℝ) / (p : ℝ) - 2) (k / p)
      + ((p : ℝ) - 1 - (residueMod p k : ℝ)) * (-1 : ℝ) ^ (k / p)
        * genBinom ((q : ℝ) / (p : ℝ) - 1) (k / p)

end Audit.A3348s27
