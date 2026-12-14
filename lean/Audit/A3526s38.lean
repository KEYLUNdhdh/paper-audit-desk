import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s38

def claim_1 : Prop :=
  ∀ (m k s : ℕ) (G B : Finset (Finset (Fin m))) (Gi Di : ℕ → Finset (Finset (Fin m))),
    1 < k → 0 < s →
    (∀ F ∈ G, F.card = k) →
    G = (Finset.Icc 1 (k - 1)).biUnion Gi →
    B = (Finset.Icc 1 (k - 1)).biUnion Di →
    (∀ i ∈ Finset.Icc 1 (k - 1), ∀ j ∈ Finset.Icc 1 (k - 1), i ≠ j → Disjoint (Gi i) (Gi j)) →
    (∀ i ∈ Finset.Icc 1 (k - 1), ∀ j ∈ Finset.Icc 1 (k - 1), i ≠ j → Disjoint (Di i) (Di j)) →
    (∀ i ∈ Finset.Icc 1 (k - 1),
      ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ)) * ((Gi i).card : ℝ) ≤ ((Di i).card : ℝ)) →
    (∀ i ∈ Finset.Icc 1 (k - 1),
      (k : ℝ) / (((k : ℝ) - 1) * (s : ℝ)) ≤ ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ)) ∧
      (1 : ℝ) / (s : ℝ) < ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ))) ∧
    (k : ℝ) / (((k : ℝ) - 1) * (s : ℝ)) * (G.card : ℝ) ≤ (B.card : ℝ)

end Audit.A3526s38
