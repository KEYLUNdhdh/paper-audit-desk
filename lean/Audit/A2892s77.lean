import Mathlib

set_option autoImplicit false

namespace Audit.A2892s77

def QuadQ := ℚ × ℚ × ℚ × ℤ × ℤ
def QnQset (n C D : ℤ) : Set QuadQ :=
  { q | ∃ α β γ r s : ℤ, q = ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ), r, n * s) ∧
    0 < (n : ℚ) * (α : ℚ) ∧ 0 < (γ : ℚ) ∧
    (β : ℚ) * (β : ℚ) - 4 * ((n : ℚ) * (α : ℚ)) * (γ : ℚ) = (D : ℚ) ∧
    Int.gcd r (n * s) = 1 ∧
    ((n : ℚ) * (α : ℚ)) * (r : ℚ) * (r : ℚ) + (β : ℚ) * (r : ℚ) * ((n * s : ℤ) : ℚ) + (γ : ℚ) * ((n * s : ℤ) : ℚ) * ((n * s : ℤ) : ℚ) = (n : ℚ) * (C : ℚ) }
def Qnh1Qset (n C D : ℤ) : Set QuadQ :=
  { q | ∃ α β γ r s : ℤ, q = ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ) / (1 : ℚ), r, n * s) ∧
    0 < (n : ℚ) * (α : ℚ) ∧ 0 < (γ : ℚ) / (1 : ℚ) ∧
    (β : ℚ) * (β : ℚ) - 4 * ((n : ℚ) * (α : ℚ)) * ((γ : ℚ) / (1 : ℚ)) = (D : ℚ) ∧
    γ ≡ α [ZMOD 1] ∧ Int.gcd r (n * s) = 1 ∧
    ((n : ℚ) * (α : ℚ)) * (r : ℚ) * (r : ℚ) + (β : ℚ) * (r : ℚ) * ((n * s : ℤ) : ℚ) + ((γ : ℚ) / (1 : ℚ)) * ((n * s : ℤ) : ℚ) * ((n * s : ℤ) : ℚ) = (C : ℚ) }
def claim_1 : Prop :=
  ∀ n C D : ℤ, 1 ≤ n → 0 < C → D < 0 → Qnh1Qset n C D = QnQset n C D

end Audit.A2892s77
