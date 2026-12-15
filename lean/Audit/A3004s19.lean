import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s19

open Finset
def barT (t : ℚ) : ℚ := 1 - t
def deltaSet {k : ℕ} (s : Finset (Fin k)) (x : Fin k → ℚ) : ℚ :=
  (∏ i ∈ s, (1 - 2 * x i)) *
    ∏ i ∈ s, ∏ j ∈ s.filter (fun j => i < j), ((x j - x i) * (x j + x i - 1))
def zVal {k : ℕ} (e : Fin k → ℤ) (x : Fin k → ℚ) (i : Fin k) : ℚ :=
  if e i = 1 then x i else 1 - x i
def claim_1 : Prop :=
  ∀ (k : ℕ) (R i : Fin k) (e : Fin k → ℤ),
    i ≠ R → (∀ j : Fin k, e j = 1 ∨ e j = -1) →
    ∃ sgn : ℚ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ x : Fin k → ℚ, zVal e x i ≠ 0 →
        deltaSet univ (Function.update x R (zVal e x i)⁻¹) =
          sgn *
            (((zVal e x i - 2) * (1 - 2 * zVal e x i) *
                (1 - (zVal e x i) ^ 2) *
                (1 - zVal e x i * barT (zVal e x i)) *
                deltaSet (univ \ {i, R}) x) /
              (zVal e x i) ^ (2 * k - 1) *
              ∏ j ∈ univ \ {i, R},
                ((1 - zVal e x i * zVal e x j) *
                  (1 - zVal e x i * barT (zVal e x j)) *
                  (zVal e x j - zVal e x i) *
                  (zVal e x j + zVal e x i - 1)))

end Audit.A3004s19
