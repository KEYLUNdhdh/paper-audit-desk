import Mathlib

set_option autoImplicit false

namespace Audit.A3331s1

noncomputable def claim_1 : Prop :=
  (∀ s : ℂ, 0 < s.re →
    Complex.Gamma s = ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (s - 1)) ∧
  (∀ s : ℂ, Complex.Gamma (s + 1) = s * Complex.Gamma s) ∧
  (∀ n : ℕ, n ≠ 0 → Complex.Gamma (n : ℂ) = (Nat.factorial (n - 1) : ℂ))

end Audit.A3331s1
