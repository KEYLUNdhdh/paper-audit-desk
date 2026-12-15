import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s4

def DegLower (ePerp : ℕ → Module.End ℚ (ℕ → ℚ)) : Prop :=
  ∀ (i : ℕ) (P : ℕ → ℚ) (k : ℕ),
    (∀ t : ℕ, k + i ≤ t → P t = 0) → (ePerp i P) k = 0

def claim_1 : Prop :=
  ∀ (q : ℚ) (Sop Cop : ℤ → Module.End ℚ (ℕ → ℚ))
    (ePerp : ℕ → Module.End ℚ (ℕ → ℚ)),
    DegLower ePerp →
    ∀ (m : ℤ) (P : ℕ → ℚ),
      (∃ N : ℕ, ∀ k : ℕ, N ≤ k → P k = 0) →
      Sop m P =
        fun k => (-q) ^ (m - 1) *
          ∑' (i : ℕ), (Cop (m + (i : ℤ)) (ePerp i P)) k

end Audit.A3257s4
