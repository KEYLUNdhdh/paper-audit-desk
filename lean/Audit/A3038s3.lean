import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s3

def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / (2 : ℝ) ^ ((d : ℝ) + 1))
    (X : Fin d → Type)
    (hXfin : ∀ i, Fintype (X i))
    (n : ℕ) (hn : 0 < n)
    (hXcard : ∀ i, n ≤ Fintype.card (X i))
    (Y : Set (∀ i : Fin d, X i))
    (hYfin : Set.Finite Y)
    (hYcard : (δ : ℝ) * ((Fintype.card (∀ i : Fin d, X i)) : ℝ) ≤
      ((hYfin.toFinset.card : ℕ) : ℝ))
    (r : ℕ) (hr : 0 < r)
    (hrb : (r : ℝ) ≤ ((Real.log (n : ℝ)) / (5 * Real.log (1 / δ))) ^
      (1 / ((d : ℝ) - 1))),
    ∃ (Z : ∀ i : Fin d, Finset (X i)),
      (∀ i, (Z i).card = r) ∧
      (∀ x : ∀ i : Fin d, X i, (∀ i, x i ∈ Z i) → x ∈ Y)

end Audit.A3038s3
