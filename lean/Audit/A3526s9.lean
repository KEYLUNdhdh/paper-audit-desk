import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s9

def Precedes (k : ℕ) (H F : Finset ℕ) : Prop :=
  ∃ f g : Fin k → ℕ, StrictMono f ∧ StrictMono g ∧ (∀ i, f i ≤ g i) ∧
    Finset.image f Finset.univ = H ∧ Finset.image g Finset.univ = F ∧ H ≠ F

def IsInitial (m k : ℕ) (G : Set (Finset ℕ)) : Prop :=
  ∀ F ∈ G, ∀ H : Finset ℕ, H.card = k → (∀ x ∈ H, x ∈ Finset.range m) →
    Precedes k H F → H ∈ G

def MatchingLe (A : Set (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset ℕ), ↑M ⊆ A →
    (∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → Disjoint X Y) → M.card ≤ s

def ImmediateShadow (G : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {H | ∃ F ∈ G, H ⊂ F ∧ H.card + 1 = F.card}

def TailEq (s k : ℕ) (F T : Finset ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ i < k ∧ T = F \ Finset.range (i * (s + 1) - 1) ∧
    ((F ∩ Finset.range (i * (s + 1) - 1)).card ≥ i + 1) ∧
    (∀ j, i < j → j < k → ¬ ((F ∩ Finset.range (j * (s + 1) - 1)).card ≥ j + 1))

def ResPlus (G : Set (Finset ℕ)) (s k : ℕ) (T : Finset ℕ) : Set (Finset ℕ) :=
  {H | ∃ F, F ∈ G ∧ TailEq s k F T ∧ T ⊆ H ∧ H ⊂ F ∧ H.card + 1 = F.card}

def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Set (Finset ℕ),
    IsInitial m k G →
    (∀ F ∈ G, F.card = k ∧ (∀ x ∈ F, x ∈ Finset.range m)) →
    MatchingLe (ImmediateShadow G) s →
    ∀ T T' : Finset ℕ, T ⊆ Finset.range m → T' ⊆ Finset.range m → T ≠ T' →
      ResPlus G s k T ∩ ResPlus G s k T' = ∅

end Audit.A3526s9
