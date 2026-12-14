import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s6

def SmoothLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ h ∧ ∀ x y : E, h x ≤ h y + fderiv ℝ h y (x - y) + (L / 2) * ‖x - y‖ ^ 2

def WeakConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ fun x => h x + (ρ / 2) * ‖x‖ ^ 2

def SubdiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E → ℝ) (x z : E) : Prop :=
  ∀ y : E, g x + @Inner.inner ℝ E _ z (y - x) ≤ g y

def NormConeAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Set E) (x v : E) : Prop :=
  ∀ y ∈ s, @Inner.inner ℝ E _ v (y - x) ≤ 0

def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xset : Set (EuclideanSpace ℝ (Fin d)))
    (D G M Lf0 Bf0 ρ0 : ℝ)
    (Lf : Fin m → ℝ) (Lc : Fin n → ℝ)
    (ρ : Fin m → ℝ) (σ : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ),
    (∀ i : Fin m, 0 ≤ Lf i) ∧ 0 ≤ Lf0 ∧ (∀ j : Fin n, 0 ≤ Lc j) ∧
    SmoothLE f0 Lf0 ∧ (∀ i : Fin m, SmoothLE (f i) (Lf i)) ∧ (∀ j : Fin n, SmoothLE (c j) (Lc j)) ∧
    IsCompact Xset ∧ Xset.Nonempty ∧ 0 ≤ D ∧
    (∀ x ∈ Xset, ∀ y ∈ Xset, ‖x - y‖ ≤ D) ∧
    (∃ x ∈ Xset, ∃ y ∈ Xset, ‖x - y‖ = D) ∧
    ConvexOn ℝ Set.univ g ∧ LowerSemicontinuous g ∧
    (∀ x ∈ Xset, |g x| ≤ G ∧ (∃ z, SubdiffAt g x z) ∧ ∀ z, SubdiffAt g x z → ∃ u, NormConeAt Xset x u ∧ ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ M ∧ z = u + w) ∧
    (∃ prox : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ∀ x z : EuclideanSpace ℝ (Fin d), g (prox x) + (1 / 2) * ‖prox x - x‖ ^ 2 ≤ g z + (1 / 2) * ‖z - x‖ ^ 2) ∧
    (∀ x ∈ Xset, |f0 x| ≤ Bf0 ∧ ‖fderiv ℝ f0 x‖ ≤ Bf0) ∧
    (∀ i : Fin m, ∀ x ∈ Xset, |f i x| ≤ Bf i ∧ ‖fderiv ℝ (f i) x‖ ≤ Bf i) ∧
    (∀ j : Fin n, ∀ x ∈ Xset, |c j x| ≤ Bc j ∧ ‖fderiv ℝ (c j) x‖ ≤ Bc j) ∧
    0 ≤ ρ0 ∧ WeakConv f0 ρ0 ∧
    (∀ i : Fin m, 0 ≤ ρ i ∧ WeakConv (f i) (ρ i)) ∧
    (∀ j : Fin n, 0 ≤ σ j ∧ WeakConv (c j) (σ j)) →
    ∀ β : ℝ, 0 < β →
      (∀ i : Fin m, WeakConv (fun x : EuclideanSpace ℝ (Fin d) => (β / 2) * (max (f i x) 0) ^ 2) (β * ρ i * Bf i)) ∧
      (∀ j : Fin n, WeakConv (fun x : EuclideanSpace ℝ (Fin d) => (β / 2) * (c j x) ^ 2) (β * σ j * Bc j))

end Audit.A3558s6
