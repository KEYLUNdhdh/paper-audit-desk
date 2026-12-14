import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s77

def QnSet : ℤ → ℤ → ℤ → Set (ℚ × ℚ × ℚ × ℤ × ℤ) :=
  fun n C D => {t | ∃ α β γ r s : ℤ,
    t = (((n * α : ℤ) : ℚ), (β : ℚ), (γ : ℚ), r, s) ∧
    0 < (n * α : ℤ) ∧ 0 < γ ∧
    β ^ 2 - 4 * (n * α) * γ = D ∧
    Int.gcd r (n * s) = 1 ∧
    (n * α) * r ^ 2 + β * r * (n * s) + γ * (n * s) ^ 2 = n * C}
def QnhSet : ℤ → ℤ → ℤ → ℤ → Set (ℚ × ℚ × ℚ × ℤ × ℤ) :=
  fun n h C D => {t | ∃ α β γ r s : ℤ,
    t = (((n * α : ℤ) : ℚ), (β : ℚ), (γ : ℚ) / (h : ℚ), r, s) ∧
    0 < ((n * α : ℤ) : ℚ) ∧ 0 < (γ : ℚ) / (h : ℚ) ∧
    (β : ℚ) ^ 2 - 4 * ((n * α : ℤ) : ℚ) * ((γ : ℚ) / (h : ℚ)) = (D : ℚ) ∧
    (γ - α) % h = 0 ∧
    Int.gcd r ((n / h) * s) = 1 ∧
    ((n * α : ℤ) : ℚ) * (r : ℚ) ^ 2 + (β : ℚ) * (r : ℚ) * ((n * s : ℤ) : ℚ) + ((γ : ℚ) / (h : ℚ)) * ((n * s : ℤ) : ℚ) ^ 2 = (C : ℚ)}
def claim_1 : Prop :=
  ∀ n C D : ℤ, 0 < n → 0 < C → D < 0 →
    ((1 : ℤ) ∣ Int.gcd n 24) → Int.gcd (n / 1 - 1) 1 = 1 →
    QnhSet n 1 C D = QnSet n C D

end Audit.A2892s77
