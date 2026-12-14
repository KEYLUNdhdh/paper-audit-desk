import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s16

def claim_1 : Prop :=
  ∀ (V : Type*) [DecidableEq V] (Y : Finset V) (s l t x q : ℕ)
    (F : Fin (s + 1) → Finset (Finset V)) (B : Finset (Finset V)),
    1 ≤ x → x ≤ s + 1 → 1 ≤ q → q ≤ s + 1 →
    s + x + 1 ≤ t →
    t * l ≤ Y.card →
    (∀ i, F i ⊆ Y.powersetCard l) →
    (∀ i j, i ≤ j → F j ⊆ F i) →
    (¬ ∃ f : Fin (s + 1) → Finset V,
      (∀ i, f i ∈ F i) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j))) →
    B.card = t →
    (∀ A ∈ B, A ∈ Y.powersetCard l) →
    (∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → Disjoint A A') →
    ((x ≤ (B ∩ F (Fin.last s)).card →
      ((∑ i : Fin s, ((B ∩ F (Fin.castSucc i)).card : ℚ))
        + q * (B ∩ F (Fin.last s)).card
        ≤ s * t + q * (B ∩ F (Fin.last s)).card - s * x)) ∧
    ((B ∩ F (Fin.last s)).card ≤ x →
      ((∑ i : Fin s, ((B ∩ F (Fin.castSucc i)).card : ℚ))
        + q * (B ∩ F (Fin.last s)).card
        ≤ s * t - (B ∩ F (Fin.last s)).card *
          (x - q * (B ∩ F (Fin.last s)).card / (s + 1)))))

end Audit.A3526s16
