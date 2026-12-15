import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s19

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)),
    C ≠ ⊥ →
    let minrk_C := sInf {r : ℕ | ∃ M ∈ C, Matrix.rank M = r ∧ r > 0}
    let dualC := {N : Matrix (Fin k) (Fin m) F |
      ∀ M ∈ C, Matrix.trace (M * Matrix.transpose N) = 0}
    let maxrk_dual := sSup {r : ℕ | ∃ N ∈ dualC, Matrix.rank N = r}
    minrk_C ≤ maxrk_dual + 1

end Audit.A2823s19
