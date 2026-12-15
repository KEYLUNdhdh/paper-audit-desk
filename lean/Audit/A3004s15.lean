import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s15

open Finset
def barT (t : ℚ) : ℚ := 1 - t
def jamieVal (k l : ℕ) (r : ℕ → ℕ) (x : ℕ → ℚ) : ℚ :=
  (∏ j ∈ Icc 1 l, barT (x (r j))) -
    (∏ i ∈ Icc 1 k, barT (x i)) *
      ∏ j ∈ Icc 1 l, ∏ i ∈ Icc (r (j - 1) + 2) (r j), x i
def claim_1 : Prop :=
  ∀ (k l : ℕ) (r : ℕ → ℕ),
    r 0 = 0 → r l = k → (∀ j : ℕ, j < l → r j < r (j + 1)) →
    ∃ POL : ℕ → (ℕ → ℚ) → ℚ,
      (∀ (p : ℕ) (x y : ℕ → ℚ),
        (∀ i : ℕ, i ≠ p - 1 → i ≠ p → x i = y i) → POL p x = POL p y) ∧
      ∀ x : ℕ → ℚ, jamieVal k l r x =
        ∑ p ∈ (Icc 2 k).filter
            (fun p => p ∉ (Icc 1 (l - 1)).image (fun j => r j + 1)),
          POL p x * barT (x p) * (1 - barT (x (p - 1)) * x p)

end Audit.A3004s15
