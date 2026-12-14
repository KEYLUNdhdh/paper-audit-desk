import Mathlib

set_option autoImplicit false

namespace Audit.A3277s3

def claim_1 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [DecidableEq Z]
    (N : ℕ) (hN : 0 < N)
    (A B : Finset Z) (G : Finset (Z × Z))
    (hA : (A.card : ℝ) ≤ N)
    (hB : (B.card : ℝ) ≤ N)
    (hG : ∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ B)
    (hC : ((G.image fun p => p.1 + p.2).card : ℝ) ≤ N)
    (hD : ((G.image fun p => p.1 + (2 : ℕ) • p.2).card : ℝ) ≤ N),
    ((G.image fun p => p.1 + (-p.2)).card : ℝ) ≤
      (N : ℝ) ^ (2 - (1 / 4 : ℝ))

end Audit.A3277s3
