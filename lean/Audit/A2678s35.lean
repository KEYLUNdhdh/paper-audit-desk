import Mathlib

set_option autoImplicit false

namespace Audit.A2678s35

def RealStablePoly {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ w : Fin m → ℂ, (∀ i, 0 < (w i).im) →
    MvPolynomial.eval w (MvPolynomial.map Complex.ofRealHom p) ≠ 0

def AboveRoots {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) : Prop :=
  ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) → 0 < MvPolynomial.eval (fun i => z i + t i) p

noncomputable def BarrierPhi {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (i : Fin m) (z : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval z (MvPolynomial.pderiv i p) / MvPolynomial.eval z p

noncomputable def RestrictionPoly {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m) : Polynomial ℝ :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) p

def claim_1 : Prop :=
  ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m),
    RealStablePoly p →
    AboveRoots p z →
    ∃ (r : ℕ) (lam : Fin r → ℝ) (a : ℝ),
      a ≠ 0 ∧
      RestrictionPoly p z i =
        Polynomial.C a * ∏ j : Fin r, (Polynomial.X - Polynomial.C (lam j)) ∧
      (∀ j, Polynomial.eval (lam j) (RestrictionPoly p z i) = 0) ∧
      (∀ t : ℝ, Polynomial.eval t (RestrictionPoly p z i) =
        MvPolynomial.eval (Function.update z i t) p) ∧
      BarrierPhi p i z =
        Polynomial.eval (z i) (Polynomial.derivative (RestrictionPoly p z i)) /
          Polynomial.eval (z i) (RestrictionPoly p z i) ∧
      BarrierPhi p i z = ∑ j : Fin r, (z i - lam j)⁻¹

end Audit.A2678s35
