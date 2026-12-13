import Mathlib

set_option autoImplicit false

namespace Audit.A2948s5

open scoped Pointwise
def Ball (G : Type*) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (n : ℝ) ≤ R ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g}
def GenPair (G : Type*) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g
def GrowthPair (G : Type*) [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  GenPair G S ∧ ((Ball G S R₀).ncard : ℝ) ≤ R₀ ^ d
def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S : Set G) (R d : ℝ),
    0 < d → d < 1 → 1 < R → GrowthPair G S R d →
      Ball G S R = Set.univ ∧ Finite G ∧ (Nat.card G : ℝ) ≤ R ^ d

end Audit.A2948s5
