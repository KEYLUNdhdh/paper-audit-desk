import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s10

noncomputable def gauss (q : ℚ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ t > s then 0 else if t = 0 then 1 else ∏ i ∈ Finset.Icc (1 : ℤ) t, (q ^ (s - i + 1) - 1) / (q ^ i - 1)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], IsPrimePow (Fintype.card F) →
  ∀ (k m : ℕ), 0 < k → 0 < m →
  ∀ (t s : ℕ), 0 ≤ t → t ≤ k → 0 ≤ s → s ≤ k →
  ∀ X : Submodule F (Fin k → F), Module.finrank F X = t →
    (Nat.card {U : Submodule F (Fin k → F) // X ≤ U ∧ Module.finrank F U = s} : ℚ) =
      gauss (Fintype.card F : ℚ) ((k : ℤ) - t) ((s : ℤ) - t)

end Audit.A2823s10
