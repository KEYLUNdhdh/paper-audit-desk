import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s3

def IsAffineLine {F : Type} [Field F] (s : Set (Fin 2 → F)) : Prop :=
  ∃ p d : Fin 2 → F, d ≠ 0 ∧ s = {x | ∃ t : F, x = p + t • d}

def AffineLine (F : Type) [Field F] : Type :=
  {s : Set (Fin 2 → F) // IsAffineLine s}

def lineThrough {F : Type} [Field F] (p q : Fin 2 → F) : Set (Fin 2 → F) :=
  {x | ∃ t : F, x = p + t • (q - p)}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (c₁ c₂ K : ℝ) (P : Finset (Fin 2 → F))
    (L : Finset (AffineLine F)),
    c₂ > c₁ → 0 < c₁ →
    (∀ p ∈ P,
      c₁ * K ≤ (Set.ncard {ℓ | ℓ ∈ L ∧ p ∈ ℓ.1} : ℝ) ∧
      (Set.ncard {ℓ | ℓ ∈ L ∧ p ∈ ℓ.1} : ℝ) ≤ c₂ * K) →
    K ≥ 4 * (L.card : ℝ) / (c₁ * (P.card : ℝ)) →
    K ≥ 8 / c₁ →
    K ^ 3 ≥ (2 : ℝ) ^ 6 * (L.card : ℝ) ^ 2 / (c₁ ^ 3 * (P.card : ℝ)) →
    ∃ p₁ ∈ P, ∃ q₁ ∈ P, p₁ ≠ q₁ ∧ ∃ G : Finset (Fin 2 → F),
      (∀ x ∈ G, x ∈ P ∧ x ∉ lineThrough p₁ q₁) ∧
      c₁ ^ 4 * K ^ 4 * (P.card : ℝ) / ((2 : ℝ) ^ 9 * (L.card : ℝ) ^ 2) ≤
        (G.card : ℝ) ∧
      (Set.ncard {ℓ | ℓ ∈ L ∧ p₁ ∈ ℓ.1 ∧ ∃ x ∈ G, x ∈ ℓ.1} : ℝ) ≤ c₂ * K ∧
      (Set.ncard {ℓ | ℓ ∈ L ∧ q₁ ∈ ℓ.1 ∧ ∃ x ∈ G, x ∈ ℓ.1} : ℝ) ≤ c₂ * K

end Audit.A3254s3
