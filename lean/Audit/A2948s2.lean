import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s2

def setPow {G : Type*} [Monoid G] (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => {g | ∃ h ∈ setPow S n, ∃ s ∈ S, g = h * s}

def Ball {G : Type*} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, (n : ℝ) ≤ R ∧ g ∈ setPow S n}

def setMul {G : Type*} [Group G] (A B : Set G) : Set G :=
  {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b}

def IsFinGenGroup {G : Type*} [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = ⊤

def IsGrowthGroup {G : Type*} [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  IsFinGenGroup S ∧ ((Ball S R₀).ncard : ℝ) ≤ R₀ ^ d

def IsQSubgroup {G : Type*} [Group G] (S G' S' : Set G) (K R : ℝ) : Prop :=
  ∃ (H : Subgroup G), (H : Set G) = G' ∧
  IsFinGenGroup S' ∧ S' ⊆ Ball S R ∧
  Ball S (K + 1) ⊆ setMul (Ball S K) (Ball S' K)

def claim_1 : Prop :=
  ∀ {G : Type*} [Group G] (S : Set G) (d κ R₀ : ℝ),
    1 ≤ d → 0 < κ → κ < 1 → R₀ ≥ 100 ^ (1 / κ) →
    IsFinGenGroup S →
    IsGrowthGroup S R₀ d →
    ∃ (G' S' : Set G) (C : ℝ),
      0 < C ∧
      IsQSubgroup S G' S' (R₀ ^ κ) (R₀ ^ κ) ∧
      (S' : Set G).ncard ≤ ⌈C ^ (d / κ)⌉₊ ∧
      IsGrowthGroup S' (R₀ ^ (1 - κ)) (d / (1 - κ)) ∧
      (G' : Set G) ∪ (Ball S (R₀ ^ κ)) = Set.univ ∧
      ∀ g : G, g ∈ setMul (G' : Set G) (Ball S (R₀ ^ κ))

end Audit.A2948s2
