import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3573s9

noncomputable def entropyH (q : ℝ) : ℝ :=
  -q * Real.log q - (1 - q) * Real.log (1 - q)

noncomputable def fGauss (p m r : ℝ) : ℝ :=
  Real.sqrt (m / p) * (Real.sqrt r + Real.sqrt (2 * entropyH r))

noncomputable def rhoGauss (p m r : ℝ) : ℝ :=
  (-1 + (1 + fGauss p m r) ^ 2) +
  (-1 + (1 + fGauss p m (2 * r)) ^ 2) +
  (-1 + (1 + fGauss p m (3 * r)) ^ 2)

noncomputable def rStar (p m : ℕ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ rhoGauss (p : ℝ) (m : ℝ) r < 1}

noncomputable def deltaConst (p m : ℕ) (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | ∀ T : Finset (Fin m), T.card ≤ S → ∀ c : Fin m → ℝ,
    (1 - δ) * (∑ j ∈ T, (c j) ^ 2) ≤ ∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2 ∧
    ∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2 ≤ (1 + δ) * (∑ j ∈ T, (c j) ^ 2)}

noncomputable def thetaConst (p m : ℕ) (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | ∀ T T' : Finset (Fin m), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : Fin m → ℝ,
    |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ j ∈ T', F i j * c' j)| ≤
      θ * Real.sqrt (∑ j ∈ T, (c j) ^ 2) * Real.sqrt (∑ j ∈ T', (c' j) ^ 2)}

noncomputable def gaussianMatrixMeasure (p m : ℕ) :
    MeasureTheory.Measure (Fin p → Fin m → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin p =>
    MeasureTheory.Measure.pi (fun _ : Fin m =>
      ProbabilityTheory.gaussianReal 0 ((1 / (p : ℝ)).toNNReal)))

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (p m : ℕ), 1 ≤ p → p ≤ m →
      ∀ S : ℕ, 1 ≤ S → (S : ℝ) / (m : ℝ) < rStar p m →
        (gaussianMatrixMeasure p m
          {F : Fin p → Fin m → ℝ |
            ¬ (deltaConst p m F S + thetaConst p m F S S + thetaConst p m F S (2 * S) < 1)}).toReal
          ≤ C * Real.exp (-c * (m : ℝ))

end Audit.A3573s9
