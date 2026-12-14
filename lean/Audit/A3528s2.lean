import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s2

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : ℕ)
    (X : SimpleGraph V)
    (A : Matrix V V ℝ)
    (belongs_to_scheme : SimpleGraph V → Matrix V V ℝ → ℕ → Prop)
    (is_distance_regular : SimpleGraph V → ℕ → Prop)
    (is_antipodal_fibres_two : SimpleGraph V → Prop)
    (admits_pst_at : SimpleGraph V → ℝ → Prop)
    (unitary_time_evolution : Matrix V V ℝ → ℝ → Matrix V V ℂ)
    (is_class_of_scheme : Matrix V V ℝ → Prop)
    (is_perm_order_two_no_fp : Matrix V V ℝ → Prop)
    (A_d : Matrix V V ℝ)
    (tau : ℝ),
    belongs_to_scheme X A d ∧ admits_pst_at X tau →
    (∃ (T : Matrix V V ℝ) (c : ℂ),
      is_perm_order_two_no_fp T ∧
      unitary_time_evolution A tau = c • T.map (fun x => (x : ℂ)) ∧
      is_class_of_scheme T) ∧
    (is_distance_regular X d →
      is_antipodal_fibres_two X ∧
      ∃ (c : ℂ), unitary_time_evolution A tau = c • A_d.map (fun x => (x : ℂ)))

end Audit.A3528s2
