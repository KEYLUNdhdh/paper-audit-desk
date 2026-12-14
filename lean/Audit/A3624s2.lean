import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s2

def claim_1 : Prop :=
  ∀ (n r : ℕ) (A : Finset (Finset (Fin n))),
    (∀ B ∈ A, B.card = r) →
    (∑ B ∈ A, ∑ C ∈ A, if B < C ∧ B ∩ C = ∅ then 1 else 0) ≥
      Nat.choose A.card 2 -
      ∑ x : Fin n, Nat.choose ((A.filter (fun B => x ∈ B)).card) 2

end Audit.A3624s2
