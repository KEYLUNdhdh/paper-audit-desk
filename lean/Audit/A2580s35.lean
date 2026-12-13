import Mathlib

set_option autoImplicit false

namespace Audit.A2580s35

noncomputable def IsRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) →
    MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) ≠ 0

noncomputable def IsAbove {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) : Prop :=
  ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
    0 < MvPolynomial.eval (fun i => z i + t i) p

noncomputable def Restriction {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) : Polynomial ℝ :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) p

noncomputable def Barrier {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  deriv (fun t => MvPolynomial.eval (Function.update z i t) p) (z i) / MvPolynomial.eval z p

def claim_1 : Prop :=
  ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m),
    IsRealStable p → IsAbove p z →
    ∃ r : ℕ, ∃ rt : Fin r → ℝ, ∃ a : ℝ, a ≠ 0 ∧
      Restriction p z i = Polynomial.C a * (∏ j : Fin r, (Polynomial.X - Polynomial.C (rt j))) ∧
      (∀ j, Polynomial.eval (rt j) (Restriction p z i) = 0) ∧
      (∀ w : ℂ, Polynomial.eval w (Polynomial.map (algebraMap ℝ ℂ) (Restriction p z i)) = 0 → w.im = 0) ∧
      Barrier p z i =
        Polynomial.eval (z i) (Polynomial.derivative (Restriction p z i)) /
          Polynomial.eval (z i) (Restriction p z i) ∧
      Polynomial.eval (z i) (Polynomial.derivative (Restriction p z i)) /
          Polynomial.eval (z i) (Restriction p z i) =
        (∑ j : Fin r, (1 : ℝ) / (z i - rt j))

end Audit.A2580s35
