import Mathlib

set_option autoImplicit false

namespace Audit.A3132s16

def deltaPerm {n : ℕ} (g : Equiv.Perm (Fin n)) : ℚ := if g = 1 then 1 else 0
def partFinset (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun p => ∑ i, (i.val + 1) * (p i).val = n)
def symQ (n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  ∏ i, ((i.val + 1 : ℚ) ^ (p i).val * (Nat.factorial (p i).val : ℚ))
def z2p (n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  ∑ γ : Equiv.Perm (Fin n), if ∀ i, (γ ^ 2).cycleType.count (i.val + 1) = (p i).val then 1 else 0
def s21sum (n : ℕ) : ℚ :=
  ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
    deltaPerm (γ ^ (2 : ℤ) * σ * γ ^ (-2 : ℤ) * σ⁻¹)
def claim_1 : Prop :=
  ∀ n : ℕ, s21sum n = (1 / (Nat.factorial n : ℚ)) *
      (∑ p ∈ partFinset n, z2p n p * symQ n p) ∧
    s21sum n = ∑ p ∈ partFinset n, (z2p n p / (Nat.factorial n : ℚ)) *
      (∏ i, ((i.val + 1 : ℚ) ^ (p i).val * (Nat.factorial (p i).val : ℚ)))

end Audit.A3132s16
