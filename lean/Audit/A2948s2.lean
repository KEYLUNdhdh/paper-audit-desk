import Mathlib

set_option autoImplicit false

namespace Audit.A2948s2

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
def KRSub (G : Type*) [Group G] (S : Set G) (H : Subgroup G) (S' : Set G) (K R : ℝ) : Prop :=
  GenPairSub G H S' ∧ S' ⊆ Ball G S R ∧
    Ball G S (K + 1) ⊆ Ball G S K * Ball G S' K
def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S : Set G) (d κ R₀ : ℝ),
    1 ≤ d → 0 < κ → κ < 1 → 100 ^ (1 / κ) ≤ R₀ → GrowthPair G S R₀ d →
      ∃ (G' : Subgroup G) (S' : Set G),
        KRSub G S G' S' (R₀ ^ κ) (R₀ ^ κ) ∧
        (∃ C Q : ℝ, 0 ≤ C ∧ 1 ≤ Q ∧ (S'.ncard : ℝ) ≤ C * Q ^ (d / κ)) ∧
        GrowthSub G G' S' (R₀ ^ (1 - κ)) (d / (1 - κ)) ∧
        (G' : Set G) * Ball G S (R₀ ^ κ) = Set.univ

end Audit.A2948s2
