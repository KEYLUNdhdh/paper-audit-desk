import Mathlib

set_option autoImplicit false

namespace Audit.A3004s19

def DeltaPoly (k : ℕ) (x : ℕ → ℚ) : ℚ :=
  (∏ j ∈ Finset.range k, (1 - 2 * x j)) *
  ∏ i ∈ Finset.range k, ∏ j ∈ Finset.filter (fun j => i < j) (Finset.range k),
    ((x j - x i) * (x j + x i - 1))
def DeltaExcl (k : ℕ) (x : ℕ → ℚ) (i R : ℕ) : ℚ :=
  (∏ j ∈ Finset.filter (fun j => j ≠ i ∧ j ≠ R) (Finset.range k), (1 - 2 * x j)) *
  ∏ a ∈ Finset.filter (fun j => j ≠ i ∧ j ≠ R) (Finset.range k),
    ∏ b ∈ Finset.filter (fun j => a < j ∧ j ≠ i ∧ j ≠ R) (Finset.range k),
      ((x b - x a) * (x b + x a - 1))
def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
  ∀ x : ℕ → ℚ, ∀ eps : ℕ → Bool, ∀ i R : ℕ, i < k → R < k → i ≠ R →
    let z : ℕ → ℚ := fun j => if eps j then x j else 1 - x j
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      DeltaPoly k (Function.update x R (1 / z i)) =
        s * ((((z i - 2) * (1 - 2 * z i) * (1 - (z i) ^ 2) *
          (1 - z i * (1 - z i)) * DeltaExcl k x i R) / (z i) ^ (2 * k - 1)) *
          ∏ j ∈ Finset.filter (fun j => j ≠ i ∧ j ≠ R) (Finset.range k),
            ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1)))

end Audit.A3004s19
