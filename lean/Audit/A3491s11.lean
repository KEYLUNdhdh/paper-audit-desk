import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s11

structure BohrSet (G : Type*) where
  carrier : Set G
  rank : ℕ
  width : ℝ
  scaled : ℝ → Set G
  regularAt : ℝ → Prop

def claim_1 : Prop :=
  ∀ (G : Type*) [Fintype G] [AddCommGroup G] (B : BohrSet G),
    ∃ lam : ℝ,
      1 / 2 ≤ lam ∧
      lam ≤ 1 ∧
      B.regularAt lam

end Audit.A3491s11
