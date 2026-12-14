import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s2

def LocLe {n k : ℕ} {F : Type*} [Field F] (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), ∃ lam : Fin n → F,
    R.card ≤ r ∧ (∀ j ∈ R, j ≠ i) ∧ ∑ j ∈ R, lam j • c j = c i

def DistCond {n k : ℕ} {F : Type*} [Field F] (c : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    (Module.finrank F (Submodule.span F {x | ∃ i ∈ S, c i = x}) : ℤ) ≤ (k : ℤ) - 1 →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] {q n k d : ℕ},
    Fintype.card F = q → IsPrimePow q →
    ∀ c : Fin n → Fin k → F,
      Module.finrank F (Submodule.span F {x | ∃ i, c i = x}) = k →
      DistCond c d → 2 ≤ d → ∀ i : Fin n,
        Module.finrank F (Submodule.span F {x | ∃ j, j ≠ i ∧ c j = x}) = k ∧ LocLe c i k

end Audit.A3759s2
