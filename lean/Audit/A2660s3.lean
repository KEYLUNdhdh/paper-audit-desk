import Mathlib

set_option autoImplicit false

namespace Audit.A2660s3

noncomputable def Qdef (l : ℕ) (μ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (t + 1) l, (1 - μ i / (1 - ∑ j ∈ Finset.Icc 1 t, μ j))

noncomputable def qmin (l : ℕ) (μ : ℕ → ℝ) : ℝ :=
  if h : (Finset.Icc 0 (l - 1)).Nonempty then
    ((Finset.Icc 0 (l - 1)).image (fun t => Qdef l μ t)).min' (h.image _)
  else
    0

def claim_1 : Prop :=
  ∀ (l : ℕ) (μ : ℕ → ℝ) (x : ℝ),
    2 ≤ l →
    0 < x →
    x ≤ 1 / ((l : ℝ) + 1) →
    0 ≤ μ 1 →
    (∀ i, 1 ≤ i → i < l → μ i ≤ μ (i + 1)) →
    (∑ i ∈ Finset.Icc 1 l, μ i) < 1 →
    (∀ i, 1 ≤ i → i ≤ l → μ i = x) →
    qmin l μ = Qdef l μ 0 ∧ Qdef l μ 0 = (1 - x) ^ l

end Audit.A2660s3
