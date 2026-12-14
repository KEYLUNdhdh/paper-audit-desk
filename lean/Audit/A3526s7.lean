import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s7

def nthElem (A : Finset ℕ) (j : ℕ) : ℕ :=
  (A.sort (· ≤ ·)).getD j 0
def PrecedesSet (A B : Finset ℕ) : Prop :=
  A.card = B.card ∧ A ≠ B ∧ ∀ j : ℕ, j < A.card → nthElem A j ≤ nthElem B j
def IsInitialFamily (G : Finset (Finset ℕ)) : Prop :=
  ∀ B ∈ G, ∀ A : Finset ℕ, PrecedesSet A B → A ∈ G
def ShadowFamily (G : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  Finset.filter (fun H => H.card = k - 1) (G.biUnion fun F => F.powerset)
def HasLargeMatching (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∃ T : Finset (Finset ℕ), T ⊆ F ∧ T.card = s + 1 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B
def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Finset (Finset ℕ),
    (∀ F ∈ G, F ⊆ Finset.Icc 1 m ∧ F.card = k) →
    IsInitialFamily G →
    ¬ HasLargeMatching (ShadowFamily G k) s →
    ∀ F ∈ G, ∃ i : ℕ, 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

end Audit.A3526s7
