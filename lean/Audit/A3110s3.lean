import Mathlib

set_option autoImplicit false

namespace Audit.A3110s3

abbrev RpCond {n : ℕ} (p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, j ≤ i → ((p : ℤ) ^ (e i - e j)) ∣ A i j
def claim_1 : Prop :=
  ∀ {n : ℕ} {p : ℕ} (e : Fin n → ℕ),
    Nat.Prime p → (∀ i, 1 ≤ e i) → Monotone e →
    (∀ A B : Matrix (Fin n) (Fin n) ℤ, RpCond p e A → RpCond p e B → RpCond p e (A + B)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℤ, RpCond p e A → RpCond p e B → RpCond p e (A * B)) ∧
    RpCond p e (0 : Matrix (Fin n) (Fin n) ℤ) ∧
    RpCond p e (1 : Matrix (Fin n) (Fin n) ℤ) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℤ, RpCond p e A → RpCond p e (-A))

end Audit.A3110s3
