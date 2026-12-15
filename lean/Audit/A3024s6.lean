import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s6

def monoTriple (H : Finset (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2) → Fin 4) : Prop :=
  ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x = c y ∧ c y = c z

def isFourColouring (V : Finset (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2) → Fin 4) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y

def isHCopy (H : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  H.card = 7 ∧ ∃ o ∈ H, ∀ p ∈ H, p ≠ o → dist p o = 1

def claim_1 : Prop :=
  ∀ (V K1 K2 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Hcopies Hc1 Hc2 : Finset (Finset (EuclideanSpace ℝ (Fin 2))))
    (A B B' : EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2) → Fin 4),
    V.card = 121 →
    K1.card = 61 →
    K2.card = 61 →
    V = K1 ∪ K2 →
    Hcopies.card = 52 →
    Hc1.card = 26 →
    Hc2.card = 26 →
    Hcopies = Hc1 ∪ Hc2 →
    (∀ H ∈ Hcopies, isHCopy H ∧ H ⊆ V) →
    (∀ H ∈ Hc1, H ⊆ K1) →
    (∀ H ∈ Hc2, H ⊆ K2) →
    A ∈ K1 →
    B ∈ K1 →
    B' ∈ K2 →
    dist A B = 4 →
    dist A B' = 4 →
    dist B B' = 1 →
    isFourColouring V c →
    ∃ H ∈ Hcopies, monoTriple H c

end Audit.A3024s6
