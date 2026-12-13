import Mathlib

set_option autoImplicit false

namespace Audit.A2706s19

def gaussian13Rows : Nat := 11180715
def gaussian13Columns : Nat := 3269560515
def steinerBlockCount : Nat := 1597245
def gaussian32 : Nat := 7

def claim_1 : Prop :=
  gaussian13Rows = 11180715 ∧
  gaussian13Columns = 3269560515 ∧
  steinerBlockCount = gaussian13Rows / gaussian32 ∧
  steinerBlockCount = 1597245

end Audit.A2706s19
