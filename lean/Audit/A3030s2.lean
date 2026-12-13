import Mathlib

set_option autoImplicit false

namespace Audit.A3030s2

def harmonicSum (m : ℕ) : ℚ :=
  Finset.sum (Finset.range (m + 1)) (fun i => (1 : ℚ) / (i + 1))

def binomialIdentity (n : ℕ) : Prop :=
  0 < n →
    Finset.sum (Finset.range (n + 1)) (fun k =>
      (k : ℚ) *
        (n.choose k) ^ 2 *
        (n + k).choose k ^ 2 *
        ((1 : ℚ) / (2 * k) +
          harmonicSum (n + k) +
          harmonicSum (n - k) -
          2 * harmonicSum k)) = 0

def claim_1 : Prop :=
  (∀ n : ℕ, binomialIdentity n) ∧
    binomialIdentity 1 ∧
    binomialIdentity 2 ∧
    binomialIdentity 3

end Audit.A3030s2
