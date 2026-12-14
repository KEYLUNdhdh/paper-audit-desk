import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s18

noncomputable def innerProd {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x * g x

noncomputable def lOneNorm {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, |f x|

noncomputable def lInfNorm {X : Type} (f : X → ℝ) : ℝ :=
  sSup (Set.range fun x : X => |f x|)

noncomputable def probEvent {X : Type} [Fintype X] (p : ℝ) (P : Finset X → Prop) : ℝ := by
  classical
  exact ∑ U : Finset X, if P U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (p ε R : ℝ),
    0 ≤ p → p ≤ 1 →
    ∀ H : X → ℝ,
      (∀ x : X, 0 ≤ H x) →
      lOneNorm H ≤ ε →
      lInfNorm H ≤ R →
      probEvent p
        (fun U : Finset X =>
          ∀ φ ψ : X → ℝ,
            (∀ x : X, |φ x - ψ x| ≤ H x) →
            |innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) φ -
              innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) ψ| ≤ 3 * ε)
        ≥ 1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2)))

end Audit.A3450s18
