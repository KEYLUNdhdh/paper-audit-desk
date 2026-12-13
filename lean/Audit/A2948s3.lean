import Mathlib

set_option autoImplicit false

namespace Audit.A2948s3

open scoped Pointwise
def Ball (G : Type*) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (n : ℝ) ≤ R ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g}
def GenPair (G : Type*) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g
def GenPairSub (G : Type*) [Group G] (H : Subgroup G) (S' : Set G) : Prop :=
  S' ⊆ H ∧ S'.Finite ∧ S'.Nonempty ∧ (∀ s ∈ S', s⁻¹ ∈ S') ∧
    ∀ g ∈ H, ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ a ∈ l, a ∈ S') ∧ l.prod = g
def GrowthPair (G : Type*) [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  GenPair G S ∧ ((Ball G S R₀).ncard : ℝ) ≤ R₀ ^ d
def GrowthSub (G : Type*) [Group G] (H : Subgroup G) (S' : Set G) (R₀ d : ℝ) : Prop :=
  GenPairSub G H S' ∧ ((Ball G S' R₀).ncard : ℝ) ≤ R₀ ^ d
def InfSub (G : Type*) [Group G] (S : Set G) (H : Subgroup G) (S' : Set G) (R : ℝ) : Prop :=
  GenPairSub G H S' ∧ S' ⊆ Ball G S R
def CommSub (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {z | ∃ a b : G, z = a * b * a⁻¹ * b⁻¹}
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (G : Type*) [Group G] (S : Set G) (d κ R₀ : ℝ),
    1 ≤ d → 0 < κ → κ < 1 → C * d ^ (C / κ) ≤ R₀ → GrowthPair G S R₀ d →
      ∃ S' : Set G, GenPairSub G (CommSub G) S' ∧
        (∀ s ∈ S', ∃ g e e' : G, e ∈ S ∧ e' ∈ S ∧
          g ∈ Ball G S ((1 / 2) * R₀ ^ κ - 4) ∧ s = g * (e * e' * e⁻¹ * e'⁻¹) * g⁻¹) ∧
        InfSub G S (CommSub G) S' (R₀ ^ κ) ∧
        GrowthSub G (CommSub G) S' (R₀ ^ (1 - κ)) (d / (1 - κ))

end Audit.A2948s3
