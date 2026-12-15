import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s82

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
    q ≥ n →
    n ≥ q - 1 →
    q > 5 →
    P.natDegree = k + 1 →
    2 < k →
    k < q - 3 →
    (distRS P k D ≠ n - k ∧
     (distRS P k D ≠ n - k ↔ ∀ b : F, ∃ S : Finset F, S ⊆ D ∧ S.card = k + 1 ∧ ∑ x ∈ S, x = b))

end Audit.A3348s82
