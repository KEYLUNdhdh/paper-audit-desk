import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s5

def ball {G : Type*} [Group G] (S : Set G) (R : ℝ) : Set G :=
  { g | ∃ (l : List G), (l.length : ℝ) ≤ R ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g }

def isGrowth {G : Type*} [Group G]
    (S : Set G) (R₀ d : ℝ) : Prop :=
  (ball S R₀).ncard ≤ R₀ ^ d

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S : Set G) (R d : ℝ),
  0 < d → d < 1 → R > 1 →
  S.Finite → S.Nonempty → (∀ s ∈ S, s⁻¹ ∈ S) →
  Subgroup.closure S = ⊤ →
  isGrowth S R d →
  Set.univ ⊆ ball S R ∧
  (ball S R).Finite ∧
  (ball S R).ncard ≤ R ^ d

end Audit.A2948s5
