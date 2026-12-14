import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s16

structure KirchhoffSetup where
  n : ℕ
  spanning_trees_count : ℕ
  Q_i : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ

def claim_1 : Prop :=
  ∀ (K : KirchhoffSetup),
    (K.spanning_trees_count : ℤ) = |K.Q_i.det|

end Audit.A3560s16
