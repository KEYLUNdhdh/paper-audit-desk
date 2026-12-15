import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s35

noncomputable def fallingReal (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))

noncomputable def genChooseReal (x : ℝ) (k : ℕ) : ℝ :=
  fallingReal x k / (k.factorial : ℝ)

def subsetSumCount (K : Type*) [Field K] [Fintype K] [DecidableEq K] (D : Finset K) (k : ℕ) (b : K) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
  ∀ (k : ℕ) (b : K),
    k % p = p - 1 →
    (∃ n : ℕ, b = (n : K)) →
    ((subsetSumCount K (Finset.univ \ {0, 1}) k b : ℕ) : ℝ) =
      (1 / (Fintype.card K : ℝ)) * genChooseReal ((Fintype.card K : ℝ) - 2) k +
      (-1 : ℝ) ^ (k + k / p) * (((Fintype.card K : ℝ) - (p : ℝ)) / (Fintype.card K : ℝ)) *
        genChooseReal ((Fintype.card K : ℝ) / (p : ℝ) - 2) (k / p)

end Audit.A3348s35
