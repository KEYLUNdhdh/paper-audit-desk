import Mathlib

set_option autoImplicit false

namespace Audit.A3024s1

open scoped EuclideanGeometry
abbrev Pt := EuclideanSpace ℝ (Fin 2)
def Proper4 {n : ℕ} (p : Fin n → Pt) (c : Fin n → Fin 4) : Prop :=
  ∀ i j : Fin n, dist (p i) (p j) = 1 → c i ≠ c j
def claim_1 : Prop :=
  (∀ c : Pt → Fin 4, (∀ x y : Pt, dist x y = 1 → c x ≠ c y) → False) ∧
  ∃ n : ℕ, ∃ p : Fin n → Pt, Function.Injective p ∧
    (∀ c : Fin n → Fin 4, ¬ Proper4 p c) ∧
    ((∃ m : ℕ, ∃ q : Fin m → Pt, Function.Injective q ∧ m = 1581 ∧
      (∀ c : Fin m → Fin 4, ¬ Proper4 q c)) ∧
     (∀ k : ℕ, ∀ q : Fin k → Pt, Function.Injective q →
       (∀ c : Fin k → Fin 4, ¬ Proper4 q c) → True))

end Audit.A3024s1
