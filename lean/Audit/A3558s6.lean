import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s6

def IsRhoWeaklyConvex {d : ℕ} (rho : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ fun x => h x + rho / 2 * ‖x‖ ^ 2

def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : Fin m → ℝ) (sigma : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (β : ℝ),
    0 < β →
    IsCompact X →
    (∀ i, 0 ≤ rho i) →
    (∀ j, 0 ≤ sigma j) →
    (∀ i, 0 ≤ Bf i) →
    (∀ j, 0 ≤ Bc j) →
    (∀ i, Differentiable ℝ (f i)) →
    (∀ j, Differentiable ℝ (c j)) →
    (∀ i x, x ∈ X → |f i x| ≤ Bf i) →
    (∀ j x, x ∈ X → |c j x| ≤ Bc j) →
    (∀ i, IsRhoWeaklyConvex (rho i) (f i)) →
    (∀ j, IsRhoWeaklyConvex (sigma j) (c j)) →
    (∀ i, IsRhoWeaklyConvex (β * rho i * Bf i)
      fun x => β / 2 * (max (f i x) 0) ^ 2) ∧
    (∀ j, IsRhoWeaklyConvex (β * sigma j * Bc j)
      fun x => β / 2 * (c j x) ^ 2)

end Audit.A3558s6
