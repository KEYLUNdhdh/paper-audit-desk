import Mathlib

set_option autoImplicit false

namespace Audit.A3132s8

def deltaPerm {n : ℕ} (g : Equiv.Perm (Fin n)) : ℚ := if g = 1 then 1 else 0
def partFinset (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun p => ∑ i, (i.val + 1) * (p i).val = n)
def symQ (n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  ∏ i, ((i.val + 1 : ℚ) ^ (p i).val * (Nat.factorial (p i).val : ℚ))
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ Z3col : ℕ → ℚ,
    Z3col n =
      (1 / (6 * (Nat.factorial n : ℚ))) * (∑ p ∈ partFinset n, symQ n p) +
      (1 / (2 * (Nat.factorial n : ℚ))) *
        (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaPerm (γ ^ (2 : ℤ) * σ * γ ^ (-2 : ℤ) * σ⁻¹)) +
      (1 / (3 * (Nat.factorial n : ℚ))) *
        (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaPerm (γ ^ 3 * σ ^ 3))

end Audit.A3132s8
