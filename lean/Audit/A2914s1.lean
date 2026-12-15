import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2914s1

def claim_1 : Prop :=
  ∀ (D : Type) [MetricSpace D] (a b : ℝ), a < b →
    ∀ (f : D → ℝ → ℝ) (pf : D → ℝ → ℝ),
      (∀ (v : D) (lam : ℝ), lam ∈ Set.Ico a b →
        HasDerivWithinAt (fun t => f v t) (pf v lam) (Set.Ico lam b) lam) →
      ContinuousOn (fun p : D × ℝ => pf p.1 p.2) (Set.univ ×ˢ Set.Ico a b) →
      ∀ (u : ℝ → D),
        ContinuousOn u (Set.Ico a b) →
        (∀ lam : ℝ, lam ∈ Set.Ico a b →
          sSup (Set.range fun v : D => f v lam) = f (u lam) lam) →
        ∀ lam : ℝ, lam ∈ Set.Ico a b →
          HasDerivWithinAt (fun t => sSup (Set.range fun v : D => f v t))
            (pf (u lam) lam) (Set.Ico lam b) lam

end Audit.A2914s1
