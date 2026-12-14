import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s3

noncomputable def PhiOver (K : Type) [Field K] (d : ℕ) : Polynomial K :=
  Polynomial.map (Int.castRingHom K) (Polynomial.cyclotomic d Int)

def claim_1 : Prop :=
  ∀ (q : ℕ) (K : Type) [Field K] [Fintype K],
    (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ p ^ k = q) →
    Fintype.card K = q →
    ∀ (r m n : ℕ), Nat.Prime r → 0 < m → 0 < n →
      PhiOver K (m * r ^ n) = (PhiOver K (m * r)).comp (Polynomial.X ^ (r ^ (n - 1)))

end Audit.A3539s3
