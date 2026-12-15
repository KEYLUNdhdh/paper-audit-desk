import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s34

def claim_1 : Prop :=
  (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ),
    Fintype.card F - n = 2 →
    ∃ D : Finset F, D = Finset.univ \ {0, 1} ∧ D.card = n) ∧
  (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ : F), a₁ ≠ a₂ →
    ∃ α β : F, α ≠ 0 ∧ α * a₁ + β = 0 ∧ α * a₂ + β = 1)

end Audit.A3348s34
