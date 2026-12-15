import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1743s1

def opWeight (n : ℕ) (a : Multiset ℕ × Finset ℕ) : Prop :=
  0 ∉ a.1 ∧ 0 ∉ a.2 ∧ a.1.sum + (∑ i ∈ a.2, i) = n

def opMex (k : ℕ) (a : Multiset ℕ × Finset ℕ) : Prop :=
  ∃ j : ℕ, (2 * (k + 2*j) + 1 ∉ a.1) ∧
    ∀ i : ℕ, i < k + 2*j → 2*i+1 ∈ a.1

noncomputable def overCoeff (n d : ℕ) : ℤ :=
  if d ≤ n then (Nat.card {a // opWeight (n-d) a} : ℤ) else 0

/-- Equation (2.6), positive degrees. The generating function convention
reads its left side with the implicit factor q^n. The product on the right
counts all overpartitions. A part size can have at most one marked copy. -/
def claim_1 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    (Nat.card {a // opWeight n a ∧ opMex (k+1) a} : ℤ) =
      ∑ j ∈ Finset.range (n+1),
        (overCoeff n ((k+2*j+1)^2) -
          overCoeff n ((k+2*j+1)^2 + (2*k+4*j+3)))

end Audit.A1743s1
