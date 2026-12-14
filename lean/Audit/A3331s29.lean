import Mathlib

set_option autoImplicit false

namespace Audit.A3331s29

noncomputable def cpow (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (r * Complex.log z)

noncomputable def middleIntegrand (R : ℝ) (s : ℂ) (lam : ℝ) (theta : ℝ) : ℂ :=
  Complex.I * Complex.exp (s * Complex.log (R : ℂ)) *
    Complex.exp (s * (theta : ℂ)) /
    cpow (1 - R * Complex.exp (Complex.I * (theta : ℂ))) (1 / lam)

noncomputable def middleIntegral (R : ℝ) (s : ℂ) (lam : ℝ) : ℂ :=
  ∫ theta in Set.Icc (-Real.pi) Real.pi, middleIntegrand R s lam theta

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ),
    0 < lam ∧ lam < 1 ∧ 0 < s.re ∧ s.re < 1 / lam →
      ∀ (eps : ℝ), 0 < eps →
        ∃ (R0 : ℝ) (delta0 : ℝ),
          1 < R0 ∧ 0 < delta0 ∧
            ∀ (R : ℝ) (delta : ℝ),
              R > R0 ∧ |delta| < delta0 →
                ‖middleIntegral R s lam‖ < eps

end Audit.A3331s29
