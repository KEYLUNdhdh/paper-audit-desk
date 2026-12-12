import Mathlib

set_option autoImplicit false

namespace Audit.A2678s16

open MeasureTheory ProbabilityTheory

noncomputable def outerMat {d : ℕ} (w : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => w a * star (w b)

noncomputable def expOuter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∫ ω, w ω a * star (w ω b) ∂μ

noncomputable def detPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then MvPolynomial.X (Option.none : Option (Fin m)) else 0) +
      ∑ i, MvPolynomial.X (Option.some i) * MvPolynomial.C (A i a b))

noncomputable def mixedApply {m : ℕ} (f : MvPolynomial (Option (Fin m)) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  (Finset.univ.toList).foldl
    (fun g i => g - MvPolynomial.pderiv (Option.some i) g) f

noncomputable def rhsVal {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval
    (fun w => match w with
      | Option.none => x
      | Option.some _ => 0)
    (mixedApply (detPoly A))

def claim_1 : Prop :=
  ∀ (d m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : Fin m → Ω → Fin d → ℂ),
    iIndepFun v μ →
    (∀ i, Measurable (v i)) →
    (∀ i, (Set.range (v i)).Finite) →
    ∀ x : ℂ,
      (∫ ω, Polynomial.eval x (Matrix.charpoly (∑ i, outerMat (v i ω))) ∂μ) =
        rhsVal (fun i => expOuter μ (v i)) x

end Audit.A2678s16
