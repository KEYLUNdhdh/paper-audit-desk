import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s72

noncomputable def distRS {F : Type*} [Field F] [DecidableEq F] (P : Polynomial F) (k : ℕ) (D : Finset F) : ℕ :=
  sInf {m | ∃ v : Polynomial F, v.natDegree ≤ k - 1 ∧ m = (D.filter fun x => Polynomial.eval x P ≠ Polynomial.eval x v).card}

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [DecidableEq F] [Fintype F] (p q n k : ℕ) (D : Finset F) (P : Polynomial F),
    CharP F p →
    p.Prime →
    q = Fintype.card F →
    n = D.card →
    0 < n →
    1 ≤ k →
    k ≤ n →
    ((P.natDegree ≤ k - 1 → distRS P k D = 0) ∧
     (k ≤ P.natDegree → P.natDegree ≤ n - 1 → n - P.natDegree ≤ distRS P k D ∧ distRS P k D ≤ n - k))

end Audit.A3348s72
