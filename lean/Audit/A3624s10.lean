import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s10

def claim_1 : Prop :=
  ∀ (n r : ℕ) (x : Fin n) (A : Finset (Fin n)),
    2 ≤ r → A.card = r → x ∉ A →
    ((Finset.powersetCard r Finset.univ).filter (fun B => x ∈ B ∧ Disjoint B A)).card =
      Nat.choose (n - r - 1) (r - 1)

end Audit.A3624s10
