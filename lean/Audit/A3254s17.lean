import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s17

noncomputable def incidences {F : Type*} [Field F] (P : Finset (F × F)) (L : Finset (AffineSubspace F (F × F))) : ℕ := by
  classical
  exact ((P ×ˢ L).filter fun ql => ql.1 ∈ ql.2).card
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (m n : ℕ) (P : Finset (F × F)) (L : Finset (AffineSubspace F (F × F))),
    P.card = m → L.card = n →
    (n : ℝ) ^ ((4 : ℝ) / 11) < (m : ℝ) →
    (m : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 8) →
    (incidences P L : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) + (n : ℝ) ∧
    (incidences P L : ℝ) ≤ 2 * (m : ℝ) ^ ((11 : ℝ) / 15) * (n : ℝ) ^ ((11 : ℝ) / 15)

end Audit.A3254s17
