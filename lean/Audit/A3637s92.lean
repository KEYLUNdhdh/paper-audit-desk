import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s92

def IsWordMetricPs (Γ : Type) [Group Γ] (d : Γ → Γ → ℝ) : Prop :=
  (∀ g h : Γ, 0 ≤ d g h) ∧
  (∀ g h : Γ, d g h = 0 ↔ g = h) ∧
  (∀ g h : Γ, d g h = d h g) ∧
  (∀ g h k : Γ, d g k ≤ d g h + d h k) ∧
  (∀ g h k : Γ, d (k * g) (k * h) = d g h) ∧
  (∀ g h : Γ, ∃ n : ℕ, d g h = n)

def IsPseudometricPs (α : Type) (d : α → α → ℝ) : Prop :=
  (∀ x y : α, 0 ≤ d x y) ∧
  (∀ x : α, d x x = 0) ∧
  (∀ x y : α, d x y = d y x) ∧
  (∀ x y z : α, d x z ≤ d x y + d y z)

def CoarselyEquivalentPs (α β : Type) (d : α → α → ℝ) (e : β → β → ℝ) : Prop :=
  ∃ f : α → β,
  ∃ g : β → α,
  ∃ ρ : ℝ → ℝ,
  ∃ δ : ℝ → ℝ,
  ∃ ρ' : ℝ → ℝ,
  ∃ δ' : ℝ → ℝ,
  ∃ C : ℝ,
  0 ≤ C ∧
  Monotone ρ ∧ Monotone δ ∧ Monotone ρ' ∧ Monotone δ' ∧
  Filter.Tendsto δ Filter.atTop Filter.atTop ∧
  Filter.Tendsto δ' Filter.atTop Filter.atTop ∧
  (∀ x y : α, e (f x) (f y) ≤ ρ (d x y)) ∧
  (∀ x y : α, δ (d x y) ≤ e (f x) (f y)) ∧
  (∀ u v : β, d (g u) (g v) ≤ ρ' (e u v)) ∧
  (∀ u v : β, δ' (e u v) ≤ d (g u) (g v)) ∧
  (∀ x : α, d x (g (f x)) ≤ C) ∧
  (∀ u : β, e u (f (g u)) ≤ C)

def claim_1 : Prop :=
  ∀ (Mt Γ : Type) [TopologicalSpace Mt] [Group Γ] [MulAction Γ Mt],
  ∀ c : Mt → ℝ,
  Continuous c →
  HasCompactSupport c →
  (∀ x : Mt, 0 ≤ c x) →
  (∀ x : Mt, ∑' g : Γ, c (g • x) = 1) →
  ∀ dΓ : Γ → Γ → ℝ,
  IsWordMetricPs Γ dΓ →
  ∃ d : Mt → Mt → ℝ,
    (∀ x y : Mt, d x y = ∑' g : Γ, ∑' h : Γ, c (g⁻¹ • x) * c (h⁻¹ • y) * dΓ g h) ∧
    IsPseudometricPs Mt d ∧
    Continuous (fun p : Mt × Mt => d p.1 p.2) ∧
    (∀ g : Γ, ∀ x y : Mt, d (g • x) (g • y) = d x y) ∧
    (∀ x : Mt, ∀ r : ℝ, IsCompact (closure {y : Mt | d x y ≤ r})) ∧
    CoarselyEquivalentPs Mt Γ d dΓ

end Audit.A3637s92
