import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s11

def claim_1 : Prop :=
  ∀ (n d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (theta : Fin (d + 1) → ℤ)
    (f : Fin (d + 1) → ℕ)
    (m : Fin (d + 1) → ℤ)
    (is_distance_regular : SimpleGraph V → Prop)
    (K2 : SimpleGraph (Fin 2))
    (admits_pst_between : SimpleGraph (V × Fin 2) → (V × Fin 2) → (V × Fin 2) → Prop)
    (admits_pst_at : SimpleGraph (V × Fin 2) → (V × Fin 2) → (V × Fin 2) → ℝ → Prop)
    (gcd_all : (Fin (d + 1) → ℤ) → ℤ),
    (Fintype.card V = n ∧
     is_distance_regular X ∧
     (∀ i : Fin d, theta ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ > theta ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∧
     (∀ i : Fin (d + 1), (theta i : ℤ) = (2 : ℤ) ^ (f i) * (m i)) ∧
     (∀ i : Fin (d + 1), Odd (m i))) →
    (∀ u : V,
      (admits_pst_between (X.boxProd K2) (u, 0) (u, 1) ↔
        (∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
        (∀ i j : Fin (d + 1), (m i - m j) % 4 = 0)) ∧
      (((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
        (∀ i j : Fin (d + 1), (m i - m j) % 4 = 0)) →
        admits_pst_at (X.boxProd K2) (u, 0) (u, 1) (Real.pi / (2 * (gcd_all theta : ℝ)))))

end Audit.A3528s11
