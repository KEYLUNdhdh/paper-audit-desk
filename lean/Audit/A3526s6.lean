import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s6

def precedes {n : ℕ} (G F : Finset (Fin n)) : Prop :=
  G ≠ F ∧
    List.Forall₂ (fun a b => a ≤ b) (G.sort (fun a b => a ≤ b)) (F.sort (fun a b => a ≤ b))

def initialFamily {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  ∀ ⦃G A⦄, G ∈ F → precedes G A → G ∈ F

def familyAt {n : ℕ} (F : Set (Finset (Fin n))) (S : Finset (Fin n)) :
    Set (Finset (Fin n)) :=
  {A | ∃ B ∈ F, B ∩ S = S ∧ A = B \ S}

def immediateShadow {n k : ℕ} (F : Set (Finset (Fin n))) :
    Set (Finset (Fin n)) :=
  {H | H.card = k - 1 ∧ ∃ A ∈ F, H ⊆ A}

def hasMatchingOfSize {n : ℕ} (F : Set (Finset (Fin n))) (r : ℕ) : Prop :=
  ∃ M : Finset (Finset (Fin n)),
    M.card = r ∧
    (∀ A ∈ M, A ∈ F) ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)

def matchingNumberLe {n : ℕ} (F : Set (Finset (Fin n))) (s : ℕ) : Prop :=
  ¬ hasMatchingOfSize F (s + 1)

def claim_1 : Prop :=
  ∀ n k s : ℕ,
    1 ≤ n →
    1 ≤ k →
    1 ≤ s →
    n ≥ k * (s + 1) →
    ∀ F : Set (Finset (Fin n)),
      (∀ A ∈ F, A.card = k) →
      initialFamily F →
      matchingNumberLe F s →
      matchingNumberLe (immediateShadow (k := k - 1) (familyAt F ∅)) s

end Audit.A3526s6
