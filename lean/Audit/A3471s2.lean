import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s2

noncomputable def condRisk (phi : ℝ → ℝ) (eta alpha : ℝ) : ℝ :=
  eta * phi alpha + (1 - eta) * phi (-alpha)

noncomputable def Hfun (phi : ℝ → ℝ) (eta : ℝ) : ℝ :=
  ⨅ a : ℝ, condRisk phi eta a

noncomputable def HminusFun (phi : ℝ → ℝ) (eta : ℝ) : ℝ :=
  ⨅ a : {a : ℝ // a * (2 * eta - 1) ≤ 0}, condRisk phi eta a.1

noncomputable def tildePsiFun (phi : ℝ → ℝ) (theta : ℝ) : ℝ :=
  HminusFun phi ((1 + theta) / 2) - Hfun phi ((1 + theta) / 2)

noncomputable def psiFun (phi : ℝ → ℝ) (theta : ℝ) : ℝ :=
  ⨆ u : ℝ, u * theta - ⨆ v : ℝ, v * u - tildePsiFun phi v

def claim_1 : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] [FiniteDimensional ℝ E] (S : Set E)
      (mu : MeasureTheory.Measure (S × ℝ)) [MeasureTheory.IsProbabilityMeasure mu]
      (phi : ℝ → ℝ) (eps lam : ℝ) (f : S → ℝ),
    (∀ x : ℝ, 0 ≤ phi x) → 1 ≤ phi 0 → Measurable f → 0 < lam →
    (∀ eta : ℝ, 0 ≤ eta → eta ≤ 1 → eta ≠ 1 / 2 →
      Hfun phi eta < HminusFun phi eta) →
    (∀ᵐ ω ∂mu, ω.2 = 1 ∨ ω.2 = -1) →
    let Rphi : ℝ := ∫ ω : S × ℝ, phi (f ω.1 * ω.2) ∂mu;
    let RphiStar : ℝ := ⨅ g : S → ℝ, ∫ ω : S × ℝ, phi (g ω.1 * ω.2) ∂mu;
    let RnatStar : ℝ := ⨅ g : S → ℝ,
      ∫ ω : S × ℝ, Set.indicator {ω : S × ℝ | g ω.1 * ω.2 ≤ 0} (fun _ => (1 : ℝ)) ω ∂mu;
    let Radv : ℝ := ∫ ω : S × ℝ,
      Set.indicator {ω : S × ℝ | ∃ x' : S, dist x'.1 ω.1.1 ≤ eps ∧ f x' * ω.2 ≤ 0}
        (fun _ => (1 : ℝ)) ω ∂mu;
    let boundaryProb : ℝ :=
      (mu {ω : S × ℝ | (∃ x' : S, dist x'.1 ω.1.1 ≤ eps ∧ f ω.1 * f x' ≤ 0) ∧
        0 < f ω.1 * ω.2}).toReal;
    let boundaryExpectation : ℝ := ∫ ω : S × ℝ,
      sSup {t : ℝ | ∃ x' : S, dist x'.1 ω.1.1 ≤ eps ∧ t = phi (f x' * f ω.1 / lam)} ∂mu;
    (Radv - RnatStar ≤
      Function.invFun (psiFun phi) (Rphi - RphiStar) + boundaryProb) ∧
    (Function.invFun (psiFun phi) (Rphi - RphiStar) + boundaryProb ≤
      Function.invFun (psiFun phi) (Rphi - RphiStar) + boundaryExpectation)

end Audit.A3471s2
