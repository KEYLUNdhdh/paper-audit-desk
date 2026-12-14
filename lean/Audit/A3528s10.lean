import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s10

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (is_distance_regular : SimpleGraph V → Prop)
    (diameter : SimpleGraph V → ℕ)
    (admits_pst : SimpleGraph V → Prop)
    (admits_pst_at : SimpleGraph V → ℝ → Prop)
    (is_complement_of_disjoint_union_k2 : SimpleGraph V → ℕ → Prop),
    (is_distance_regular X ∧ diameter X = 2) →
    ((admits_pst X ↔ ∃ m : ℕ, Even m ∧ is_complement_of_disjoint_union_k2 X m) ∧
     ((∃ m : ℕ, Even m ∧ is_complement_of_disjoint_union_k2 X m) → admits_pst_at X (Real.pi / 2)))

end Audit.A3528s10
