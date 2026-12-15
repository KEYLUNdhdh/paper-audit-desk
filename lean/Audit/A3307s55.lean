import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s55

def subShift (A : Set ℕ) (n : ℕ) : Set ℕ := {m | m + n ∈ A}
def subUltra (A : Set ℕ) (q : Ultrafilter ℕ) : Set ℕ := {n | subShift A n ∈ q.toFilter}
def claim_1 : Prop :=
  ¬ (∀ p q : Ultrafilter ℕ, ∀ A : Set ℕ,
    subUltra A q ∈ p.toFilter ↔ subUltra A p ∈ q.toFilter)

end Audit.A3307s55
