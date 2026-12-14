import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s19

def claim_1 : Prop :=
  ∀ (N k t d r : ℕ) (S P0 Pi : Finset (Fin N)),
    (Pi ∩ S).card + (d - 2) + (t - 1) * (r + 1) = k + t - 1 →
    ((Pi ∩ S).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 →
    Pi.card = r + 1 →
    ((Pi ∩ P0).card : ℤ) = (r : ℤ) - (d : ℤ) + 3 →
    ((Pi \ P0).card : ℤ) = (r : ℤ) + 1 - ((r : ℤ) - (d : ℤ) + 3) →
    ((Pi \ P0).card : ℤ) = (d : ℤ) - 2 →
    1 ≤ (d : ℤ) - 2 →
    ((Pi ∩ P0 ∩ S).card : ℤ) < (r : ℤ) - (d : ℤ) + 2 ∨
      (((Pi ∩ P0 ∩ S).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 ∧ ¬ (Pi \ P0 ⊆ S))

end Audit.A3759s19
