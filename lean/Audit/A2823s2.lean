import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s2

def traceProd {F : Type*} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  (M * N.transpose).trace
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] {k m : ℕ}, 0 < k → 0 < m →
    ∀ M N : Matrix (Fin k) (Fin m) F,
      traceProd M N = ∑ i : Fin m, ∑ t : Fin k, M t i * N t i

end Audit.A2823s2
