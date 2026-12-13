import Mathlib

set_option autoImplicit false

namespace Audit.A3004s15

noncomputable def jamiePoly (k l : ℕ) (r : ℕ → ℕ) : MvPolynomial ℕ ℚ :=
  (∏ j ∈ Finset.range l, (1 - MvPolynomial.X (r (j + 1) - 1))) -
    ((∏ i ∈ Finset.range k, (1 - MvPolynomial.X i)) *
      (∏ j ∈ Finset.range l,
        ∏ i ∈ Finset.Icc (r j + 2) (r (j + 1)), MvPolynomial.X (i - 1)))
noncomputable def claim_1 : Prop :=
  ∀ (k l : ℕ) (r : ℕ → ℕ),
    1 ≤ l →
    1 ≤ k →
    r 0 = 0 →
    r l = k →
    (∀ j : ℕ, j < l → r j < r (j + 1)) →
    ∃ POL : ℕ → MvPolynomial ℕ ℚ,
      (∀ q : ℕ,
        (POL q).vars ∩ {q - 1, q} = ∅) ∧
      jamiePoly k l r =
        ∑ q ∈ Finset.filter
            (fun q => 1 ≤ q ∧
              q ∉ ((Finset.range l).filter (fun j => 1 ≤ j)).image r)
            (Finset.range k),
          POL q * (1 - MvPolynomial.X q) *
            (1 - (1 - MvPolynomial.X (q - 1)) * MvPolynomial.X q)

end Audit.A3004s15
