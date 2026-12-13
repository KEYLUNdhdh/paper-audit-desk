import Mathlib

set_option autoImplicit false

namespace Audit.A2892s82

def mulM (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)
def powM : ℕ → (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ)
  | 0, _ => (1, 0, 0, 1)
  | m + 1, x => mulM x (powM m x)
def FiniteOrderM (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ powM m x = (1, 0, 0, 1)
def OrderIsM (x : ℤ × ℤ × ℤ × ℤ) (m : ℕ) : Prop :=
  powM m x = (1, 0, 0, 1) ∧
  ∀ t : ℕ, 0 < t → t < m → powM t x ≠ (1, 0, 0, 1)
def claim_1 : Prop :=
  ∀ (n h n' α β γ : ℤ),
    0 < h →
    n = h * n' →
    (β ^ 2 - 4 * n' * α * γ) < 0 →
    (β ^ 2 - 4 * n' * α * γ) % 8 = 1 →
    ((∀ a b c d : ℤ,
        a * d - n' * b * c = 1 →
        a * c ≡ b * d [ZMOD h] →
        a * d - n' * b * c = 1) ∧
     (∀ a b c d : ℤ,
        a * d - n' * b * c = 1 →
        FiniteOrderM (a, b, n' * c, d) →
        ∃ m : ℕ, OrderIsM (a, b, n' * c, d) m ∧
          (m = 2 ∨ m = 4 ∨ m = 6)) ∧
     (∀ a b c d : ℤ,
        a * d - n' * b * c = 1 →
        a * c ≡ b * d [ZMOD h] →
        α = α * a ^ 2 + β * a * c + n' * γ * c ^ 2 →
        γ = n' * α * b ^ 2 + β * b * d + γ * d ^ 2 →
        FiniteOrderM (a, b, c, d) ∧
        ((a, b, c, d) = (1, 0, 0, 1) ∨
          (a, b, c, d) = (-1, 0, 0, -1))))

end Audit.A2892s82
