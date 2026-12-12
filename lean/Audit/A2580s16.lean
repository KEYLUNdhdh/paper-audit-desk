import Mathlib

set_option autoImplicit false

namespace Audit.A2580s16

noncomputable def outerMat {d : ℕ} (w : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => w a * star (w b)

noncomputable def sumOuterMat {d m : ℕ} {Ω : Type*} (v : Fin m → Ω → Fin d → ℂ) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, outerMat (v i ω)

noncomputable def covarianceMatrix {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (v : Fin m → Ω → Fin d → ℂ) (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => MeasureTheory.integral μ fun ω => v i ω a * star (v i ω b)

noncomputable def polyCoeff (p : Polynomial ℂ) (k : ℕ) : ℂ :=
  Polynomial.eval 0 ((Polynomial.derivative)^[k] p) / (Nat.factorial k : ℂ)

noncomputable def expectedCharPoly {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (v : Fin m → Ω → Fin d → ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (MeasureTheory.integral μ fun ω => polyCoeff (Matrix.charpoly (sumOuterMat v ω)) k) * Polynomial.X ^ k

noncomputable def detPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (Option (Fin m)) ℂ :=
  Matrix.det fun a b => (if a = b then MvPolynomial.X (none : Option (Fin m)) else 0) + ∑ i, MvPolynomial.X (some i) * MvPolynomial.C (A i a b)

noncomputable def subsetCoeff {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin m)) (k : ℕ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ))
    ((fun Q : MvPolynomial (Option (Fin m)) ℂ => MvPolynomial.pderiv (none : Option (Fin m)) Q)^[k]
      (S.toList.foldr (fun i Q => MvPolynomial.pderiv (some i : Option (Fin m)) Q) (detPoly A)))
    / (Nat.factorial k : ℂ)

noncomputable def mixedPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), ∑ S ∈ Finset.powerset Finset.univ, Polynomial.C (((-1 : ℂ) ^ S.card) * subsetCoeff A S k) * Polynomial.X ^ k

def claim_1 : Prop :=
  ∀ (d m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (v : Fin m → Ω → (Fin d → ℂ)),
    ProbabilityTheory.iIndepFun v μ →
    (∀ i, Measurable (v i)) →
    (∀ i, (Set.range (v i)).Finite) →
    expectedCharPoly μ v = mixedPoly (fun i => covarianceMatrix μ v i)

end Audit.A2580s16
