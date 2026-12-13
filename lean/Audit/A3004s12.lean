import Mathlib

set_option autoImplicit false

namespace Audit.A3004s12

noncomputable def deltaRat {k : ℕ} (y : Fin k → RatFunc (MvPolynomial (Fin k) ℚ)) : RatFunc (MvPolynomial (Fin k) ℚ) :=
  (∏ i : Fin k, (1 - 2 * y i)) *
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ((y j - y i) * (y j + y i - 1))

noncomputable def xRat {k : ℕ} (i : Fin k) : RatFunc (MvPolynomial (Fin k) ℚ) :=
  algebraMap (MvPolynomial (Fin k) ℚ) (RatFunc (MvPolynomial (Fin k) ℚ)) (MvPolynomial.X i)

noncomputable def fOf {k : ℕ} (a : Fin k → ℤ) (y : Fin k → RatFunc (MvPolynomial (Fin k) ℚ)) : RatFunc (MvPolynomial (Fin k) ℚ) :=
  ((∏ i : Fin k, (y i) ^ ((k : ℤ) - a i + ((i.val : ℤ) + 1))) * deltaRat y) /
    (∏ i : Fin k, ((y i) ^ (2 * k) * ((1 - y i) ^ (2 * k))))

def claim_1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ),
    1 ≤ k →
    (∀ i : Fin k, 2 ≤ a i) →
    (∀ i : Fin k, a i ≤ (k : ℤ)) →
    (∀ i j : Fin k, i ≤ j → a j ≤ a i) →
    (∑ g : Equiv.Perm (Fin k) × (Fin k → Bool),
      fOf a (fun i : Fin k => if g.2 (g.1 i) then 1 - xRat (g.1 i) else xRat (g.1 i))) = 0

end Audit.A3004s12
