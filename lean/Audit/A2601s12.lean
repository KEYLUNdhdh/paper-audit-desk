import Mathlib

set_option autoImplicit false

namespace Audit.A2601s12

open scoped Classical

noncomputable def B (c : ℝ) (s : ℕ) : ℝ :=
  c * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))

noncomputable def denFinset (B : ℝ) : Finset ℕ :=
  if h : Set.Finite {b : ℕ | 0 < b ∧ (Nat.totient b : ℝ) ≤ B} then
    h.toFinset
  else ∅

noncomputable def zeroFinset (B : ℝ) : Finset ℚ :=
  (denFinset B).biUnion fun b =>
    ((Finset.range (b + 1)).filter fun a =>
      1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b).image fun a =>
        (a : ℚ) / (b : ℚ)

noncomputable def primeDivisors (b : ℕ) : Finset ℕ :=
  (Finset.range (b + 1)).filter fun p => Nat.Prime p ∧ p ∣ b

noncomputable def A1 (B : ℝ) (r : ℚ) : ℝ :=
  ∏ b ∈ denFinset B,
    Real.rpow (b : ℝ)
      ((2 * (r : ℝ) + 1) * (Nat.totient b : ℝ))

noncomputable def A2 (B : ℝ) (r : ℚ) : ℝ :=
  ∏ b ∈ denFinset B,
    ∏ p ∈ primeDivisors b,
      Real.rpow (p : ℝ)
        (((2 * (r : ℝ) + 1) * (Nat.totient b : ℝ)) /
          ((p : ℝ) - 1))

noncomputable def f (r : ℚ) (s : ℕ) (B x : ℝ) : ℝ :=
  Real.rpow ((x + 2 * (r : ℝ) + 1) / x)
      ((zeroFinset B).card : ℝ) *
    Real.rpow ((x + (r : ℝ)) / (x + (r : ℝ) + 1))
      ((s : ℝ) + 1)

noncomputable def g (r : ℚ) (s : ℕ) (B X : ℝ) : ℝ :=
  A1 B r * A2 B r *
    Real.rpow (r.den : ℝ)
      ((2 * (r : ℝ) + 1) * ((zeroFinset B).card : ℝ)) *
    Real.rpow (X + 2 * (r : ℝ) + 1)
      ((2 * (r : ℝ) + 1) * ((zeroFinset B).card : ℝ)) *
    Real.rpow
      (Real.rpow (X + (r : ℝ)) (r : ℝ) /
        Real.rpow (X + (r : ℝ) + 1) ((r : ℝ) + 1))
      ((s : ℝ) + 1)

noncomputable def x0 (r : ℚ) (s : ℕ) (B : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ f r s B x = 1}

noncomputable def zetaR (n : ℕ) : ℝ :=
  (riemannZeta (n : ℂ)).re

def admissible (r : ℚ) (c : ℝ) (s : ℕ) : Prop :=
  Odd s ∧
    1 < (s : ℝ) ∧
    0 < B c s ∧
    1 < B c s ∧
    10 * (2 * (r : ℝ) + 1) * (B c s) ^ 2 ≤ (s : ℝ)

noncomputable def limitTerm (r : ℚ) (c : ℝ) (s : ℕ) : ℝ :=
  if admissible r c s then
    Real.rpow
      (g r s (B c s) (x0 r s (B c s)))
      (1 / ((s : ℝ) + 1))
  else 0

def claim_1 : Prop :=
  ∀ r : ℚ, 0 < r →
    ∀ c : ℝ, 0 < c →
      Filter.Tendsto
        (limitTerm r c)
        Filter.atTop
        (nhds
          (Real.exp
              (((zetaR 2 * zetaR 3) / (4 * zetaR 6)) *
                (2 * (r : ℝ) + 1) * c ^ 2) *
            (Real.rpow (r : ℝ) (r : ℝ) /
              Real.rpow ((r : ℝ) + 1) ((r : ℝ) + 1))))

end Audit.A2601s12
