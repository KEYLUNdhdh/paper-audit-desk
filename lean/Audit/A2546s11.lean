import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s11

def Vset (m : ℕ) : Finset ℕ :=
  Finset.Icc 1 m

def pairsSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Vset m) ×ˢ (Vset m)).filter (fun p => p.1 < p.2)

def crossSet (m : ℕ) (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (pairsSet m).filter (fun p => (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))

def familyK (m k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Vset m).powersetCard (2 * k)).image (fun A => crossSet m A ((Vset m) \ A))

def claim_1 : Prop :=
  ∀ m k : ℕ, m = 4 * k →
    IsPrimePow k →
    ∀ parts : Finset (Finset (Finset (ℕ × ℕ))),
      parts.biUnion (fun P => P) = familyK m k →
      (∀ P ∈ parts, P.Nonempty) →
      (∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q) →
      (∀ P ∈ parts, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → (X ∩ Y).card ≠ 2 * k ^ 2) →
      (((Nat.choose m (m / 2) : ℝ) / 2) / (2 * (Nat.choose (m - 1) (m / 4 - 1) : ℝ)) ≤ (parts.card : ℝ))

end Audit.A2546s11
