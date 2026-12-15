import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s5

def fhat (N m k : ℕ) : ℕ :=
  if N - m ≤ k then 0
  else if N / 2 ≤ k then 2 * (N - m - k)
  else N - 2 * m
def claim_1 : Prop :=
  ∀ N m k : ℕ,
    fhat N m k =
      (if N - m ≤ k then 0
       else if N / 2 ≤ k ∧ k < N - m then 2 * (N - m - k)
       else N - 2 * m)

end Audit.A3489s5
