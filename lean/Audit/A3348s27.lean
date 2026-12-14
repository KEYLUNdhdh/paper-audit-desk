import Mathlib

set_option autoImplicit false

namespace Audit.A3348s27

noncomputable def fallR : ℝ → ℕ → ℝ := fun x k => ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def binomR : ℝ → ℕ → ℝ := fun x k => fallR x k / ((Nat.factorial k : ℕ) : ℝ)
noncomputable def dkR : ℕ → ℕ → ℕ → ℝ := fun q p k => -(-1 : ℝ) ^ (k + k / p) * ((Nat.factorial k : ℕ) : ℝ) * binomR ((q : ℝ) / (p : ℝ) - 1) (k / p)
noncomputable def R1R : ℕ → ℕ → ℕ → ℝ := fun q p k => (-1 : ℝ) ^ k * dkR q p k / ((Nat.factorial k : ℕ) : ℝ)
noncomputable def R2R : ℕ → ℕ → ℕ → ℝ := fun q p k => ∑ j ∈ Finset.range (k + 1), R1R q p j
def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : Fintype F) (p q k : ℕ) (_ : CharP F p),
    Nat.Prime p → Fintype.card F = q →
    (R1R q p k = -(-1 : ℝ) ^ (k / p) * binomR ((q : ℝ) / (p : ℝ) - 1) (k / p)) ∧
    R2R q p k = -(p : ℝ) * (-1 : ℝ) ^ (k / p) * binomR ((q : ℝ) / (p : ℝ) - 2) (k / p) +
      ((p : ℝ) - 1 - ((k % p : ℕ) : ℝ)) * (-1 : ℝ) ^ (k / p) * binomR ((q : ℝ) / (p : ℝ) - 1) (k / p)

end Audit.A3348s27
