import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s8

def sortedVals {m : ℕ} (A : Finset (Fin m)) : List ℕ :=
  (A.sort (· ≤ ·)).map Fin.val
def Precedes {m : ℕ} (A B : Finset (Fin m)) : Prop :=
  A.card = B.card ∧ A ≠ B ∧ List.Forall₂ (· ≤ ·) (sortedVals A) (sortedVals B)
def IsInitial {m : ℕ} (k : ℕ) (G : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ ((Finset.univ : Finset (Fin m)).powersetCard k), ∀ F ∈ G, Precedes A F → A ∈ G
noncomputable def matchingNumber {m : ℕ} (Fam : Finset (Finset (Fin m))) : ℕ :=
  sSup {t : ℕ | ∃ sub ∈ Fam.powerset, sub.card = t ∧ ∀ A ∈ sub, ∀ B ∈ sub, A ≠ B → Disjoint A B}
def shadowFam {m : ℕ} (k : ℕ) (G : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard (k - 1)).filter (fun H => ∃ F ∈ G, H ⊆ F)
def famGi {m : ℕ} (k s i : ℕ) (G : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  G.filter (fun F => (i + 1 ≤ (F.filter (fun x => x.val < i * (s + 1) - 1)).card) ∧ ∀ j ∈ Finset.range k, i < j → ¬ (j + 1 ≤ (F.filter (fun x => x.val < j * (s + 1) - 1)).card))
def tailSet {m : ℕ} (s i : ℕ) (F : Finset (Fin m)) : Finset (Fin m) :=
  F.filter (fun x => ¬ x.val < i * (s + 1) - 1)
def resShadow {m : ℕ} (k s i : ℕ) (G : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  (shadowFam k (famGi k s i G)).filter (fun H => ∃ F ∈ famGi k s i G, tailSet s i F ⊆ H ∧ H ⊆ F)
def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Finset (Finset (Fin m)),
    G ⊆ ((Finset.univ : Finset (Fin m)).powersetCard k) →
    IsInitial k G →
    matchingNumber (shadowFam k G) ≤ s →
    (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
      ((i + 1 : ℝ) / ((i : ℝ) * (s : ℝ))) * ((famGi k s i G).card : ℝ) ≤ ((resShadow k s i G).card : ℝ)) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ k - 1 → 1 ≤ j → j ≤ k - 1 → i ≠ j →
      Disjoint (resShadow k s i G) (resShadow k s j G))

end Audit.A3526s8
