import Mathlib

set_option autoImplicit false

namespace Audit.A3132s11

def partFinset (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun p => ∑ i, (i.val + 1) * (p i).val = n)
def symQ (n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  ∏ i, ((i.val + 1 : ℚ) ^ (p i).val * (Nat.factorial (p i).val : ℚ))
def claim_1 : Prop :=
  ∀ d n : ℕ, 2 ≤ d → ∀ Zdncol : ℕ → ℕ → ℚ,
    Zdncol d n =
      (∑ p ∈ partFinset n, (1 / (symQ n p) ^ 2) *
        (∏ i, ((i.val + 1 : ℚ) ^ (d * (p i).val) *
          (Nat.factorial (d * (p i).val) : ℚ)))) ∧
    Zdncol d n =
      (∑ p ∈ partFinset n,
        ∏ i, ((i.val + 1 : ℚ) ^ ((d - 2) * (p i).val) *
          (Nat.factorial (d * (p i).val) : ℚ) /
          ((Nat.factorial (p i).val : ℚ) ^ 2)))

end Audit.A3132s11
