import Mathlib

set_option autoImplicit false

namespace Audit.A2568s16

open MeasureTheory

noncomputable def outerProd {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => v a * star (v b)

noncomputable def covEntry {Ω : Type} [MeasurableSpace Ω] {d m : ℕ}
    (μ : Measure Ω) (v : Fin m → Ω → Fin d → ℂ) (i : Fin m) (a b : Fin d) : ℂ :=
  ∫ ω, v i ω a * star (v i ω b) ∂μ

noncomputable def detPoly {Ω : Type} [MeasurableSpace Ω] {d m : ℕ}
    (μ : Measure Ω) (v : Fin m → Ω → Fin d → ℂ) (x : ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (fun a b => (if a = b then MvPolynomial.C x else 0) +
    ∑ i, MvPolynomial.X i * MvPolynomial.C (covEntry μ v i a b))

noncomputable def applyDerivOps {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  List.foldl (fun acc i => acc - MvPolynomial.pderiv i acc) p (List.finRange m)

noncomputable def rhsVal {Ω : Type} [MeasurableSpace Ω] {d m : ℕ}
    (μ : Measure Ω) (v : Fin m → Ω → Fin d → ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ)) (applyDerivOps (detPoly μ v x))

noncomputable def lhsVal {Ω : Type} [MeasurableSpace Ω] {d m : ℕ}
    (μ : Measure Ω) (v : Fin m → Ω → Fin d → ℂ) (x : ℂ) : ℂ :=
  ∫ ω, Matrix.det (x • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, outerProd (v i ω)) ∂μ

def claim_1 : Prop :=
  ∀ (d m : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
    (v : Fin m → Ω → Fin d → ℂ),
    (∀ i, Measurable (v i)) →
    (∀ i, Set.Finite (Set.range (v i))) →
    ProbabilityTheory.iIndepFun v μ →
    ∀ x : ℂ, lhsVal μ v x = rhsVal μ v x

end Audit.A2568s16
