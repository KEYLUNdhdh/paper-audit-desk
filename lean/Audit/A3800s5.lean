import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s5

noncomputable def vecNorm {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (y i) ^ 2)

def outerProd {d : ℕ} (y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => y i * y j

noncomputable def matNorm2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ v : Fin d → ℝ, vecNorm v = 1 ∧
    t = vecNorm (fun i => ∑ j, A i j * v j)}

noncomputable def expectedOuter {d : ℕ}
    (p : MeasureTheory.Measure (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ y, y i * y j ∂p

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d q : ℕ) (Ω : Set (Fin d → ℝ))
      (p : MeasureTheory.Measure (Fin d → ℝ)) (M : ℝ),
      MeasureTheory.IsProbabilityMeasure p →
      (∀ᵐ y ∂p, y ∈ Ω) →
      sSup (vecNorm '' Ω) ≤ M →
      matNorm2 (expectedOuter p) ≤ 1 →
      0 < q →
      ∫ ω : Fin q → (Fin d → ℝ),
        matNorm2 (((q : ℝ)⁻¹ • ∑ i, outerProd (ω i)) - expectedOuter p)
        ∂(MeasureTheory.Measure.pi fun _ => p)
        ≤ min (C * M * Real.sqrt (Real.log (q : ℝ) / (q : ℝ))) 1

end Audit.A3800s5
