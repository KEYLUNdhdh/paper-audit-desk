import Mathlib

set_option autoImplicit false

namespace Audit.A2948s4

open scoped Pointwise
def Ball (G : Type*) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (n : ℝ) ≤ R ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g}
def GenPair (G : Type*) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g
def GenPairSub (G : Type*) [Group G] (H : Subgroup G) (S' : Set G) : Prop :=
  S' ⊆ H ∧ S'.Finite ∧ S'.Nonempty ∧ (∀ s ∈ S', s⁻¹ ∈ S') ∧
    ∀ g ∈ H, ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ a ∈ l, a ∈ S') ∧ l.prod = g
def KRSub (G : Type*) [Group G] (S : Set G) (H : Subgroup G) (S' : Set G) (K R : ℝ) : Prop :=
  GenPairSub G H S' ∧ S' ⊆ Ball G S R ∧
    Ball G S (K + 1) ⊆ Ball G S K * Ball G S' K
def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S : Set G) (d : ℝ) (I : ℕ),
    1 ≤ d → 1 ≤ I → GenPair G S →
      ∀ (G' : Subgroup G), Nat.card (G ⧸ G') ≤ I →
        ∃ S' : Set G, S' ⊆ Ball G S ((2 * I + 1 : ℕ) : ℝ) ∧ GenPairSub G G' S' ∧
          KRSub G S G' S' ((2 * I + 1 : ℕ) : ℝ) ((2 * I + 1 : ℕ) : ℝ)

end Audit.A2948s4
