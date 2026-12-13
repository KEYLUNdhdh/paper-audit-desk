import Mathlib

set_option autoImplicit false

namespace Audit.A3070s9

def hasTable4 (n1 n2 N1 N2 r : ℕ) (eta : ℕ → ℕ → ℕ → ℚ) (freq : ℚ → ℚ) : Prop :=
  freq 0 = 1 ∧
  freq ((n1 : ℚ) * (n2 : ℚ)) = 1 ∧
  (∀ k : ℕ, k < N2 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 - ((n1 : ℚ) / 2) * eta N2 r k) = ((r : ℚ) - 1) / (N2 : ℚ)) ∧
  (∀ k : ℕ, k < N2 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 + ((n1 : ℚ) / 2) * eta N2 r k) = ((r : ℚ) - 1) / (N2 : ℚ)) ∧
  (∀ j : ℕ, j < N1 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 - ((n2 : ℚ) / 2) * eta N1 r j) = ((r : ℚ) - 1) / (N1 : ℚ)) ∧
  (∀ j : ℕ, j < N1 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 + ((n2 : ℚ) / 2) * eta N1 r j) = ((r : ℚ) - 1) / (N1 : ℚ)) ∧
  (∀ j k : ℕ, j < N1 → k < N2 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 - (1 / 2) * eta N1 r j * eta N2 r k) = ((r : ℚ) - 1) / (N2 : ℚ)) ∧
  (∀ j k : ℕ, j < N1 → k < N2 → freq (((n1 : ℚ) * (n2 : ℚ)) / 2 + (1 / 2) * eta N1 r j * eta N2 r k) = ((r : ℚ) - 1) / (N2 : ℚ))
def claim_1 : Prop :=
  ∀ (p q s m r n1 n2 N1 N2 : ℕ) (eta : ℕ → ℕ → ℕ → ℚ) (freq : ℚ → ℚ),
    Nat.Prime p → 0 < s → q = p ^ s → 0 < m → r = q ^ m →
    r - 1 = n1 * N1 → r - 1 = n2 * N2 → Nat.Coprime n1 n2 → q = 2 →
    hasTable4 n1 n2 N1 N2 r eta freq

end Audit.A3070s9
