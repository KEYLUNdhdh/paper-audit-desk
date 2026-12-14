import Mathlib

set_option autoImplicit false

namespace Audit.A3304s2

def PivotWitness {n : ℕ} (Fam : Finset (Finset (Fin n))) (A X B : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y ⊆ Finset.univ \ A ∧ Y.card = r ∧ B ∈ Fam ∧ B = (A \ X) ∪ Y
def AntiPivotWitness {n : ℕ} (Fam : Finset (Finset (Fin n))) (A Y B : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ X : Finset (Fin n), X ⊆ A ∧ X.card = r ∧ B ∈ Fam ∧ B = (A \ X) ∪ Y
def claim_1 : Prop :=
  (∀ (n r : ℕ) (Fam : Finset (Finset (Fin n))) (A X B : Finset (Fin n)),
    X ⊆ A → X.card = r → PivotWitness Fam A X B r →
      ∀ F : Finset (Fin n), F ⊆ A → (F ⊆ B ↔ F ∩ X = ∅)) ∧
  (∀ (n r : ℕ) (Fam : Finset (Finset (Fin n))) (A Y B : Finset (Fin n)),
    Y ⊆ Finset.univ \ A → Y.card = r → AntiPivotWitness Fam A Y B r →
      ∀ F : Finset (Fin n), A ⊆ F → (B ⊆ F ↔ Y ⊆ F))

end Audit.A3304s2
