import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s77

noncomputable def countDiff {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (u v : Polynomial F) : ℕ :=
  (D.filter fun x => Polynomial.eval x (u - v) ≠ 0).card

noncomputable def IsDeepHole {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (u : Polynomial F) : Prop :=
  (∀ v : Polynomial F, v.natDegree < k → D.card - k ≤ countDiff D u v) ∧
    ∃ v : Polynomial F, v.natDegree < k ∧ countDiff D u v = D.card - k

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ),
    let n := D.card
    let q := Fintype.card F
    0 < n →
    1 ≤ k →
    k ≤ n →
    k ≤ n - 1 →
    (∀ u : Polynomial F, u.natDegree = k → IsDeepHole D k u) ∧
      Nat.card {w : Polynomial F // w.natDegree = k} = (q - 1) * q ^ k

end Audit.A3348s77
