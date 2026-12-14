import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s26

def suppVec {k q : Nat} (v : Fin k → ZMod q) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0
def claim_1 : Prop :=
  ∀ (k h q : Nat) (Γ : Fin h → Finset (Fin k))
    (cvec : Fin h → (Fin k → ZMod q)) (J : Finset (Fin h))
    (μ : Fin h → ZMod q) (I : Finset (Fin k)),
    (∀ j ∈ J, μ j ≠ 0) →
    I = (J.biUnion Γ) \ suppVec (∑ j ∈ J, μ j • cvec j) →
    (I.card : Int) ≤ (J.card : Int) - 1

end Audit.A3759s26
