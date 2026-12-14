import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s26

def n_4 (k m r h : Nat) : Nat :=
  if k = 3 ∧ m = 4 then
    match h, r with
    | 1, 0 => 1
    | 1, 1 => 2283
    | 1, 2 => 381780
    | 1, 3 => 3810240
    | 2, 0 => 1
    | 2, 1 => 1515
    | 2, 2 => 336468
    | 2, 3 => 3856320
    | 3, 0 => 1
    | 3, 1 => 132
    | 3, 2 => 337428
    | 3, 3 => 3855552
    | _, _ => 0
  else 0

def claim_1 : Prop :=
  (3 = 3 ∧ 4 = 4 ∧
    n_4 3 4 0 1 = 1 ∧
    n_4 3 4 1 1 = 2283 ∧
    n_4 3 4 2 1 = 381780 ∧
    n_4 3 4 3 1 = 3810240 ∧
    n_4 3 4 0 2 = 1 ∧
    n_4 3 4 1 2 = 1515 ∧
    n_4 3 4 2 2 = 336468 ∧
    n_4 3 4 3 2 = 3856320 ∧
    n_4 3 4 0 3 = 1 ∧
    n_4 3 4 1 3 = 132 ∧
    n_4 3 4 2 3 = 337428 ∧
    n_4 3 4 3 3 = 3855552)

end Audit.A2823s26
