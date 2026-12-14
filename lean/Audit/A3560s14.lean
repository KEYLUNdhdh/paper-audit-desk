import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s14

structure AlgorithmFourBounds where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  DivG : Type
  q : V
  K_plus : DivG
  D1 : DivG
  D2 : DivG
  b_q : V → DivG → ℚ
  sub_div : DivG → DivG → DivG
  step2_borrowing_moves : ℕ
  step3_firing_moves : ℕ

def claim_1 : Prop :=
  ∀ (A : AlgorithmFourBounds),
    ((A.step2_borrowing_moves : ℚ) ≤ A.b_q A.q (A.sub_div A.K_plus A.D1)) ∧
    ((A.step3_firing_moves : ℚ) ≤ A.b_q A.q A.D2)

end Audit.A3560s14
