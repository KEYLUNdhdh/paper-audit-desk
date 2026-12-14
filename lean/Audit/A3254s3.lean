import Mathlib

set_option autoImplicit false

namespace Audit.A3254s3

def onLine {F : Type} [Field F] (l : F × F × F) (p : F × F) : Prop :=
  l.1 * p.1 + l.2.1 * p.2 = l.2.2
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (c₁ c₂ K : ℝ) (m n : ℕ)
    (P : Set (F × F)) (L : Set (F × F × F)),
    0 < c₁ → c₁ < c₂ →
    Set.Finite P → Set.Finite L → Set.ncard P = m → Set.ncard L = n →
    (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) →
    (∀ p ∈ P, c₁ * K ≤ (Set.ncard {l | l ∈ L ∧ onLine l p} : ℝ) ∧
      (Set.ncard {l | l ∈ L ∧ onLine l p} : ℝ) ≤ c₂ * K) →
    K ≥ 4 * (n : ℝ) / (c₁ * (m : ℝ)) →
    K ≥ 8 / c₁ →
    K ^ 3 ≥ 2 ^ 6 * (n : ℝ) ^ 2 / (c₁ ^ 3 * (m : ℝ)) →
    ∃ p₁ ∈ P, ∃ q₁ ∈ P, p₁ ≠ q₁ ∧
      ∃ G : Set (F × F), Set.Finite G ∧ G ⊆ P ∧
        (∀ g ∈ G, ¬ ((q₁.1 - p₁.1) * (g.2 - p₁.2) =
          (q₁.2 - p₁.2) * (g.1 - p₁.1))) ∧
        c₁ ^ 4 * K ^ 4 * (m : ℝ) / (2 ^ 9 * (n : ℝ) ^ 2) ≤ (Set.ncard G : ℝ) ∧
        (∃ S ⊆ L, Set.Finite S ∧ (∀ l ∈ S, onLine l p₁) ∧
          (Set.ncard S : ℝ) ≤ c₂ * K ∧ ∀ g ∈ G, ∃ l ∈ S, onLine l g) ∧
        (∃ S ⊆ L, Set.Finite S ∧ (∀ l ∈ S, onLine l q₁) ∧
          (Set.ncard S : ℝ) ≤ c₂ * K ∧ ∀ g ∈ G, ∃ l ∈ S, onLine l g)

end Audit.A3254s3
