import Mathlib

set_option autoImplicit false

namespace Audit.A3336s92

def CoarseEquiv {X Y : Type} (dx : X → X → ℝ) (dy : Y → Y → ℝ) : Prop :=
  ∃ f : X → Y, ∃ g : Y → X,
    (∃ ρ : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → ρ a ≤ ρ b) ∧
      ∀ x y : X, dy (f x) (f y) ≤ ρ (dx x y)) ∧
    (∃ δ : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → δ a ≤ δ b) ∧
      ∀ x y : X, δ (dx x y) ≤ dy (f x) (f y)) ∧
    (∃ ρ : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → ρ a ≤ ρ b) ∧
      ∀ x y : Y, dx (g x) (g y) ≤ ρ (dy x y)) ∧
    (∃ δ : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → δ a ≤ δ b) ∧
      ∀ x y : Y, δ (dy x y) ≤ dx (g x) (g y)) ∧
    ∃ C : ℝ, 0 < C ∧ (∀ x : X, dx (g (f x)) x ≤ C) ∧
      ∀ y : Y, dy (f (g y)) y ≤ C

def claim_1 : Prop :=
  ∀ (M Mtilde Γ : Type) [TopologicalSpace M] [TopologicalSpace Mtilde]
    [T2Space M] [T2Space Mtilde] [Group Γ] [MulAction Γ Mtilde] [MetricSpace Γ],
    CompactSpace M →
    (∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) →
    (∃ p : Mtilde → M, Continuous p ∧ IsCoveringMap p ∧
      (∀ (g : Γ) (x : Mtilde), p (g • x) = p x) ∧ SimplyConnectedSpace Mtilde) →
    ∃ c : Mtilde → ℝ, Continuous c ∧ HasCompactSupport c ∧
      (∀ x : Mtilde, 0 ≤ c x) ∧
      (∀ x : Mtilde, ∑' g : Γ, c (g • x) = 1) ∧
      ∃ d : Mtilde → Mtilde → ℝ,
        (∀ x y : Mtilde, d x y =
          ∑' p : Γ × Γ, c (p.1⁻¹ • x) * c (p.2⁻¹ • y) * dist p.1 p.2) ∧
        (∀ x y : Mtilde, Summable fun p : Γ × Γ =>
          c (p.1⁻¹ • x) * c (p.2⁻¹ • y) * dist p.1 p.2) ∧
        (∀ x y : Mtilde, 0 ≤ d x y) ∧
        (∀ x : Mtilde, d x x = 0) ∧
        (∀ x y : Mtilde, d x y = d y x) ∧
        (∀ x y z : Mtilde, d x z ≤ d x y + d y z) ∧
        Continuous (fun p : Mtilde × Mtilde => d p.1 p.2) ∧
        (∀ (a : Γ) (x y : Mtilde), d (a • x) (a • y) = d x y) ∧
        (∀ (x : Mtilde) (r : ℝ), IsCompact (closure {y : Mtilde | d x y < r})) ∧
        CoarseEquiv d (fun a b : Γ => dist a b) ∧
        ∀ c' : Mtilde → ℝ, Continuous c' → HasCompactSupport c' →
          (∀ x : Mtilde, 0 ≤ c' x) →
          (∀ x : Mtilde, ∑' g : Γ, c' (g • x) = 1) →
          ∃ d' : Mtilde → Mtilde → ℝ,
            (∀ x y : Mtilde, d' x y =
              ∑' p : Γ × Γ, c' (p.1⁻¹ • x) * c' (p.2⁻¹ • y) * dist p.1 p.2) ∧
            CoarseEquiv d d'

end Audit.A3336s92
