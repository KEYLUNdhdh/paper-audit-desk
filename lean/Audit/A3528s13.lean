import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s13

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : ℕ)
    (X : SimpleGraph V)
    (lambda : Fin (d + 1) → ℝ)
    (belongs_to_scheme : SimpleGraph V → Prop)
    (alpha_val : ℝ)
    (u v : V)
    (t : ℝ)
    (T_relation : Matrix V V ℝ)
    (is_perm_matrix_order_two_no_fixed_points : Matrix V V ℝ → Prop)
    (I_plus I_minus : Set (Fin (d + 1)))
    (ord2 : ℤ → ℕ)
    (admits_pst_between_at : SimpleGraph V → V → V → ℝ → Prop),
    (belongs_to_scheme X ∧
     (∀ i : Fin d, lambda ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ > lambda ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) →
    (admits_pst_between_at X u v t ↔
      (is_perm_matrix_order_two_no_fixed_points T_relation ∧
       (∀ i : Fin (d + 1), ∃ z : ℤ, lambda i = z) ∧
       (∀ (int_lambda : Fin (d + 1) → ℤ) (int_alpha : ℤ),
         (∀ i, (int_lambda i : ℝ) = lambda i) →
         (int_alpha : ℝ) = alpha_val →
         (∀ j ∈ I_plus, ord2 (int_lambda 0 - int_lambda j) > ord2 int_alpha) ∧
         (∀ l ∈ I_minus, ord2 (int_lambda 0 - int_lambda l) = ord2 int_alpha)) ∧
       (∃ k : ℤ, Odd k ∧ t = k * (Real.pi / alpha_val))))

end Audit.A3528s13
