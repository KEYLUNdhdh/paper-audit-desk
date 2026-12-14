import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3421s14

def Cval (s : ℕ → ℤ) (N k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1), s i * s (i + k)

def claim_1 : Prop :=
  ∀ s : ℕ → ℤ,
    (∀ i ∈ Finset.Ico 1 13, s i = 1 ∨ s i = -1) →
    Cval s 12 3 =
      s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 +
        s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 ∧
    s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 +
        s 1 * s 4 + s 1 * s 4 + s 1 * s 4 + s 1 * s 4 =
      (s 1 * s 4 + s 4 * s 7 + s 7 * s 10) +
        (s 2 * s 5 + s 5 * s 8 + s 8 * s 11) +
        (s 3 * s 6 + s 6 * s 9 + s 9 * s 12)

end Audit.A3421s14
