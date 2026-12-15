import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s22

def val3 (n : ℕ) : ℤ :=
  if n % 6 = 0 then 1
  else if n % 6 = 1 then 26
  else if n % 6 = 2 then 19
  else if n % 6 = 3 then 26
  else if n % 6 = 4 then 1
  else 8
def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ) (n : ℕ), W (3 * n) ≡ val3 n [ZMOD 27]

end Audit.A3306s22
