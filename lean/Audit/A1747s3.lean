import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1747s3

def O_n (n : ℕ) : ℕ :=
  107 + 92 * n + 126 * n ^ 2 + 338 * n ^ 3

def GutmanIndex (n : ℕ) : ℕ :=
  O_n n

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    GutmanIndex (O_n n) = 107 + 92 * n + 126 * n ^ 2 + 338 * n ^ 3

end Audit.A1747s3
