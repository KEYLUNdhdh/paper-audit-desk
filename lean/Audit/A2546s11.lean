import Mathlib

set_option autoImplicit false

namespace Audit.A2546s11

def claimIsPrimePower (k : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ 0 < q ∧ p ^ q = k

def claimCrossPairs {m : ℕ} (A : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun p => ∃ x ∈ A, ∃ y, y ∉ A ∧ p = {x, y})

def claimFamilyK (m k : ℕ) : Finset (Finset (Finset (Fin m))) :=
  (Finset.univ.powersetCard (2 * k)).image claimCrossPairs

def claimRealizesMinimalIntersection {m : ℕ} (k : ℕ) (S T : Finset (Finset (Fin m))) : Prop :=
  ∃ A C : Finset (Fin m), A.card = 2 * k ∧ C.card = 2 * k ∧ (A ∩ C).card = k ∧ S = claimCrossPairs A ∧ T = claimCrossPairs C

def claim_1 : Prop :=
  ∀ m k : ℕ, m = 4 * k → claimIsPrimePower k →
    ∀ P : Finset (Finset (Finset (Finset (Fin m)))),
      P.biUnion (fun X => X) = claimFamilyK m k →
      (∀ X ∈ P, X.Nonempty) →
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
      (∀ X ∈ P, ∀ S ∈ X, ∀ T ∈ X, S ≠ T → ¬ claimRealizesMinimalIntersection k S T) →
      ((Nat.choose m (m / 2) : ℝ) / 2) / (2 * (Nat.choose (m - 1) (m / 4 - 1) : ℝ)) ≤ (P.card : ℝ)

end Audit.A2546s11
